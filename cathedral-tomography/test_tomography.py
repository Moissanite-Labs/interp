"""Synthetic offline tests for geometry and interventions."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import torch
from cathedral_tomography import cartan, geometry, surgery


torch.set_num_threads(1)


class GeometryTests(unittest.TestCase):
    def test_cartan_frobenius(self):
        m = np.random.default_rng(9).normal(size=(9, 9))
        s, a = cartan.cartan(m)
        np.testing.assert_allclose(s, s.T)
        np.testing.assert_allclose(a, -a.T)
        self.assertAlmostEqual(float(np.sum(s*a)), 0, places=12)
        self.assertAlmostEqual(float(np.sum(s*s)+np.sum(a*a)), float(np.sum(m*m)), places=12)

    def test_gaussian_null(self):
        rng = np.random.default_rng(1)
        result = cartan.ov_decomposition(np.eye(4), np.eye(4), rng, draws=300)
        self.assertEqual(result['skew_fraction'], 0)
        self.assertEqual(len(result['gaussian_product_null']), 300)
        self.assertGreater(result['gaussian_product_null'].mean(), 0.25)
        self.assertLess(result['gaussian_product_null'].mean(), 0.55)

    def test_tree_delta(self):
        # Four leaves on a star with unequal branch lengths.
        lengths = np.array([1., 2., 3., 4.])
        d = lengths[:,None] + lengths[None,:]
        np.fill_diagonal(d, 0)
        self.assertEqual(geometry.four_point(d)['delta'][0], 0)

    def test_curvature(self):
        x = np.array([[1.,0.,0.], [0.,1.,0.], [-1.,0.,0.], [0.,-1.,0.]])
        result = geometry.curvature(x, [[0,1,2,3]])
        self.assertAlmostEqual(result['spherical']['delta'][0], np.pi/2)
        self.assertGreater(result['spherical']['ptolemy_excess'][0], 0)

    def test_distortion_and_collapse(self):
        x = np.array([[0.,0.], [1.,0.], [0.,2.]])
        self.assertAlmostEqual(geometry.distortion(x, 3*x)['kappa'], 1)
        collapsed = geometry.distortion(x, np.zeros_like(x))
        self.assertEqual(collapsed['collapsed'], 3)
        self.assertTrue(np.isinf(collapsed['kappa']))

    def test_layerwise_radial(self):
        x = np.array([[1.,0.], [0.,1.], [1.,1.]])
        states = np.stack([x, 2*x], axis=1)
        self.assertAlmostEqual(geometry.layerwise_geometry(states)[0]['radial_energy_fraction'], 1)

    def test_homeostasis(self):
        h = np.array([[1.,0.], [1.,0.], [1.,0.]])
        a = np.array([[1.,1.], [2.,1.], [3.,1.]])
        result = cartan.subblock_homeostasis(h, a, -a)
        np.testing.assert_allclose(result['cosine'], -1)
        self.assertAlmostEqual(result['radial_correlation'], -1)

    def test_antipodes(self):
        result = cartan.antipodal_census([[1.,0.],[-1.,0.],[0.,1.]], 0.9)
        self.assertEqual(result['pairs'], [(0,1)])
        self.assertEqual(result['mutual_pairs'], [(0,1)])
        self.assertEqual(result['pair_count'], 3)

    def test_invalid_geometry(self):
        with self.assertRaises(ValueError):
            geometry.curvature(np.zeros((4, 3)))
        with self.assertRaises(ValueError):
            geometry.distortion(np.ones((3, 2)), np.ones((3, 2)))


class SurgeryTests(unittest.TestCase):
    def setUp(self):
        self.x = torch.tensor([[2.,0.,0.], [0.,3.,0.]], dtype=torch.float64)
        self.y = torch.tensor([[3.,4.,1.], [2.,4.,1.]], dtype=torch.float64)

    def test_radial_zero(self):
        edit = surgery.radial_zero(self.x, self.y)
        torch.testing.assert_close(((edit-self.x)*self.x).sum(-1), torch.zeros(2, dtype=self.x.dtype), atol=1e-14, rtol=0)

    def test_sphere_lock(self):
        edit = surgery.sphere_lock(self.x, self.y)
        torch.testing.assert_close(edit.norm(dim=-1), self.x.norm(dim=-1))

    def test_angular_zero_and_reversal(self):
        edit = surgery.angular_zero(self.x, self.y)
        torch.testing.assert_close(edit / edit.norm(dim=-1, keepdim=True), self.x / self.x.norm(dim=-1, keepdim=True))
        reversed_state = surgery.angular_zero(self.x[:1], -self.x[:1])
        torch.testing.assert_close(reversed_state, -self.x[:1])

    def test_matched_tangent(self):
        edit = surgery.matched_random_tangent_zero(self.x, self.y, torch.Generator().manual_seed(7))
        removed = self.y-edit
        u = self.x/self.x.norm(dim=-1, keepdim=True)
        torch.testing.assert_close((removed*u).sum(-1), torch.zeros(2, dtype=self.x.dtype), atol=1e-14, rtol=0)
        torch.testing.assert_close(removed.norm(dim=-1), ((self.y-self.x)*u).sum(-1).abs())

    def test_rank_truncate(self):
        for rank in (0, 1, 2):
            result = surgery.rank_truncate(self.x, self.y, rank) - self.x
            self.assertLessEqual(int(torch.linalg.matrix_rank(result, atol=1e-12).item()), rank)
        torch.testing.assert_close(surgery.rank_truncate(self.x, self.y, 2), self.y)

    def test_joint_replay_and_hooks(self):
        class Block(torch.nn.Module):
            def __init__(self, delta):
                super().__init__()
                self.register_buffer('delta', delta)
            def forward(self, x):
                return x + self.delta
        blocks = torch.nn.ModuleList([Block(torch.tensor([1.,1.,0.], dtype=self.x.dtype)) for _ in range(4)])
        edits = surgery.joint_interior_radial_edits(len(blocks))
        self.assertEqual(set(edits), {1, 2})
        expected = surgery.replay(blocks, self.x, edits)
        baseline = surgery.replay(blocks, self.x)
        with surgery.intervention_hooks(blocks, edits):
            hooked = surgery.replay(blocks, self.x)
            torch.testing.assert_close(hooked, expected)
        torch.testing.assert_close(surgery.replay(blocks, self.x), baseline)
        self.assertFalse(torch.allclose(expected, baseline))

    def test_hook_cleanup_on_exception(self):
        block = torch.nn.Identity()
        with self.assertRaises(RuntimeError):
            with surgery.intervention_hooks([block], {0: surgery.radial_zero}):
                raise RuntimeError('sentinel')
        self.assertEqual(len(block._forward_hooks), 0)

    def test_forward_kl_and_flip(self):
        ref = torch.tensor([[0.,1.,2.], [4.,0.,-2.]], dtype=torch.float64)
        new = torch.tensor([[2.,1.,0.], [4.,0.,-2.]], dtype=torch.float64)
        result = surgery.compare_logits(ref, new)
        p = torch.softmax(ref[0], -1)
        expected = (p * (torch.log_softmax(ref[0], -1)-torch.log_softmax(new[0], -1))).sum()
        torch.testing.assert_close(result['kl'][0], expected)
        self.assertEqual(result['flip_count'], 1)
        self.assertEqual(result['flip_rate'].item(), 0.5)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            surgery.sphere_lock(self.x, torch.zeros_like(self.x))
        with self.assertRaises(ValueError):
            surgery.matched_random_tangent_zero(torch.ones(1,1), torch.ones(1,1))
        with self.assertRaises(ValueError):
            surgery.rank_truncate(self.x, self.y, 3)


if __name__ == '__main__':
    unittest.main(verbosity=2)
