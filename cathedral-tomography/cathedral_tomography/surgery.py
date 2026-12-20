"""Residual interventions in PyTorch, with optional scoped module hooks."""
from contextlib import contextmanager
import torch


def _parts(before, after):
    if before.shape != after.shape or before.ndim < 1 or not torch.is_floating_point(before) or not torch.is_floating_point(after):
        raise ValueError("expected matching floating-point state tensors")
    if not torch.isfinite(before).all() or not torch.isfinite(after).all():
        raise ValueError("states must be finite")
    n = torch.linalg.vector_norm(before, dim=-1, keepdim=True)
    if torch.any(n == 0):
        raise ValueError("base state must be nonzero")
    u = before / n
    delta = after - before
    radial = (delta * u).sum(dim=-1, keepdim=True) * u
    return u, delta, radial


def radial_zero(before, after):
    _, _, radial = _parts(before, after)
    return after - radial


def sphere_lock(before, after):
    _parts(before, after)
    n = torch.linalg.vector_norm(after, dim=-1, keepdim=True)
    if torch.any(n == 0):
        raise ValueError("sphere lock requires nonzero output")
    return after * (torch.linalg.vector_norm(before, dim=-1, keepdim=True) / n)


def angular_zero(before, after):
    """Retain the signed radial update; a sufficiently negative update reverses direction."""
    _, _, radial = _parts(before, after)
    return before + radial


def matched_random_tangent_zero(before, after, generator=None):
    u, _, radial = _parts(before, after)
    if before.shape[-1] < 2:
        raise ValueError("a tangent direction requires at least two dimensions")
    z = torch.randn(before.shape, dtype=before.dtype, device=before.device, generator=generator)
    z = z - (z*u).sum(dim=-1, keepdim=True)*u
    zn = torch.linalg.vector_norm(z, dim=-1, keepdim=True)
    if torch.any(zn <= torch.finfo(z.dtype).eps):
        raise ValueError("sampled degenerate tangent direction")
    # Preserve the signed radial coefficient, as in the endpoint experiment.
    coefficient = (radial*u).sum(dim=-1, keepdim=True)
    return after - coefficient * z / zn


def rank_truncate(before, after, rank):
    """Keep the leading singular components across all flattened observations."""
    _parts(before, after)
    d = (after - before).reshape(-1, before.shape[-1])
    if not isinstance(rank, int) or isinstance(rank, bool) or not 0 <= rank <= min(d.shape):
        raise ValueError("rank outside matrix dimensions")
    u, s, vh = torch.linalg.svd(d, full_matrices=False)
    return before + ((u[:, :rank] * s[:rank]) @ vh[:rank]).reshape_as(before)


def replay(blocks, state, edits=None):
    """Hook-free sequential replay; edits maps block indices to (before, after) operators."""
    edits = {} if edits is None else edits
    for i, block in enumerate(blocks):
        before = state
        state = block(state)
        if i in edits:
            state = edits[i](before, state)
    return state


def joint_interior_radial_edits(block_count):
    """Map all blocks except the first and last to radial ablation."""
    if not isinstance(block_count, int) or block_count < 2:
        raise ValueError("block_count must be at least two")
    return {i: radial_zero for i in range(1, block_count - 1)}


@contextmanager
def intervention_hooks(blocks, edits):
    """Install temporary hooks on modules taking a state as first positional input.

    Tensor outputs and tuples whose first element is a tensor are supported.
    Repeated calls edit each invocation, using its live input. Hooks are always removed.
    """
    handles = []
    try:
        for index, operator in edits.items():
            if not isinstance(index, int) or index < 0 or index >= len(blocks):
                raise ValueError("invalid block index")
            def hook(module, args, output, op=operator):
                if not args or not isinstance(args[0], torch.Tensor):
                    raise TypeError("block must receive a tensor as first positional input")
                if isinstance(output, torch.Tensor):
                    return op(args[0], output)
                if isinstance(output, tuple) and output and isinstance(output[0], torch.Tensor):
                    return (op(args[0], output[0]), *output[1:])
                raise TypeError("block must return a tensor or a tensor-first tuple")
            handles.append(blocks[index].register_forward_hook(hook))
        yield
    finally:
        for handle in handles:
            handle.remove()


def compare_logits(reference, intervention):
    """Forward KL(reference || intervention), averaged over all leading positions."""
    if reference.shape != intervention.shape or reference.ndim < 1 or reference.shape[-1] == 0:
        raise ValueError("logits must have matching nonempty vocabulary axes")
    if not torch.isfinite(reference).all() or not torch.isfinite(intervention).all():
        raise ValueError("logits must be finite")
    lp = torch.log_softmax(reference.double(), dim=-1)
    lq = torch.log_softmax(intervention.double(), dim=-1)
    kl = (lp.exp() * (lp - lq)).sum(dim=-1)
    flips = lp.argmax(dim=-1) != lq.argmax(dim=-1)
    return {"kl": kl, "mean_kl": kl.mean(), "flips": flips,
            "flip_count": int(flips.sum().item()), "flip_rate": flips.double().mean()}
