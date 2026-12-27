#!/usr/bin/env python3
"""Read-only exact verifier for the I2 interaction-order top-ID study.

Shares no code with the generator. Every reported number is computed here from
integers or fractions. With no arguments it prints one canonical JSON report.
It writes nothing inside the bundle. Missing or empty input ends with status 2.
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import io
import itertools
import json
import os
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

README_SHA256 = "f110410a7701206af437928cb9a2fb042be1c706a359952a2ab85bb395227d54"
LEAN_RECEIPT_SHA256 = "32bab4ad9bce2dcc4e0f0caa068d80e0e8970b72100046ac35e0662b91334ad1"

ROOT = Path(__file__).resolve().parent.parent


class VerifyError(Exception):
    def __init__(self, kind: str, message: str = "") -> None:
        super().__init__(f"[{kind}] {message}")
        self.kind = kind
        self.message = message


def require(cond: bool, kind: str, message: str = "") -> None:
    if not cond:
        raise VerifyError(kind, message)


def _reject_json_float(token: str) -> None:
    raise VerifyError("JSON_FLOAT", "binary number in JSON: " + token[:40])


def _reject_json_const(token: str) -> None:
    raise VerifyError("JSON_CONSTANT", "non-finite JSON constant: " + token[:40])


def _unique_pairs(pairs: list) -> dict:
    out: dict = {}
    for key, value in pairs:
        require(key not in out, "JSON_DUPLICATE_KEY", "duplicate key " + key[:40])
        out[key] = value
    return out


NO_INPUT = "CS33_NO_INPUT"


def parse_json(raw: Any) -> Any:
    require(b"\r" not in raw, "JSON_CRLF")
    require(raw.endswith(b"\n"), "JSON_NO_TRAILING_LF")
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_unique_pairs,
            parse_float=_reject_json_float,
            parse_constant=_reject_json_const,
        )
    except VerifyError:
        raise
    except ValueError:
        raise VerifyError("JSON_SYNTAX", "malformed JSON") from None


def exact_typed_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(exact_typed_eq(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


def need_keys(obj: Any, keys: set, kind: str) -> None:
    require(type(obj) is dict and set(obj) == keys, kind, "unexpected key set")


def is_int(value: Any) -> bool:
    return type(value) is int


def int_list(value: Any) -> bool:
    return type(value) is list and all(type(v) is int for v in value)


def sha(raw: Any) -> str:
    return hashlib.sha256(raw).hexdigest()


def canonical(payload: Any) -> str:
    return json.dumps(payload, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"


def ipow(base: int, exp: int) -> int:
    require(exp >= 0, "BAD_EXPONENT")
    out = 1
    for _ in range(exp):
        out *= base
    return out


def imod(a: int, m: int) -> int:
    require(is_int(a) and is_int(m) and m > 0, "BAD_MOD")
    return divmod(a, m)[1]


def gcd2(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, imod(a, b)
    return a


# ----------------------------------------------------------------- source guard

ALLOWED_PY_IMPORTS = frozenset(
    ("argparse", "ast", "copy", "hashlib", "io", "itertools", "json", "os", "re", "sys",
     "counterfactual_harness")
)
ALLOWED_PY_FROM_MODULES = frozenset(
    ("__future__", "fractions", "pathlib", "typing", "counterfactual_harness",
     "counterfactual_harness.selftest", "counterfactual_harness.cli")
)
ALLOWED_IMP_GEN = frozenset((("hashlib", None), ("itertools", None), ("json", None), ("sys", None)))
ALLOWED_IMP_VER = frozenset((
    ("argparse", None), ("ast", None), ("copy", None), ("counterfactual_harness", None),
    ("hashlib", None), ("io", None), ("itertools", None), ("json", None), ("os", None),
    ("re", None), ("sys", None),
))
ALLOWED_FROM_GEN = {
    "__future__": frozenset(("annotations",)),
    "pathlib": frozenset(("Path",)),
    "typing": frozenset(("Any",)),
}
ALLOWED_FROM_VER = {
    "__future__": frozenset(("annotations",)),
    "counterfactual_harness": frozenset(("cli",)),
    "counterfactual_harness.selftest": frozenset(("run_self_test",)),
    "fractions": frozenset(("Fraction",)),
    "pathlib": frozenset(("Path",)),
    "typing": frozenset(("Any",)),
}
ALLOWED_MOD_ATTRS_GEN = {
    "hashlib": frozenset(("sha256",)),
    "itertools": frozenset(("combinations", "combinations_with_replacement", "product")),
    "json": frozenset(("dumps",)),
    "sys": frozenset(("stdout",)),
}
ALLOWED_MOD_ATTRS_VER = {
    "argparse": frozenset(("ArgumentParser",)),
    "ast": frozenset((
        "Assert", "Assign", "AsyncFor", "AsyncFunctionDef", "AsyncWith", "Attribute",
        "AugAssign", "BinOp", "Call", "ClassDef", "Compare", "Constant", "Delete",
        "DictComp", "Div", "ExceptHandler", "For", "FormattedValue", "FunctionDef",
        "GeneratorExp", "Global", "Import", "ImportFrom", "In", "Is", "IsNot",
        "Lambda", "ListComp", "Load", "Mod", "Module", "Name", "NamedExpr",
        "Nonlocal", "Pass", "Pow", "Raise", "SetComp", "Starred", "Store",
        "Subscript", "alias", "arg", "iter_child_nodes", "keyword", "parse", "walk",
    )),
    "copy": frozenset(("deepcopy",)),
    "counterfactual_harness": frozenset(("grade_verdict", "parse_strict_json")),
    "hashlib": frozenset(("sha256",)),
    "io": frozenset(("StringIO",)),
    "itertools": frozenset(("combinations", "combinations_with_replacement", "product")),
    "json": frozenset(("dumps", "loads")),
    "os": frozenset(("path",)),
    "re": frozenset(("findall", "fullmatch")),
    "sys": frozenset(("dont_write_bytecode", "path", "stdout")),
}
ALLOWED_ATTRS_GEN = frozenset((
    "add", "append", "bit_length", "combinations", "combinations_with_replacement",
    "count", "dumps", "encode", "get", "hexdigest", "items", "join", "joinpath",
    "mkdir", "parent", "product", "resolve", "setdefault", "sha256", "stdout",
    "update", "values", "write", "write_bytes",
))
ALLOWED_ATTRS_VER = frozenset((
    "ArgumentParser", "Assert", "Assign", "AsyncFor", "AsyncFunctionDef", "AsyncWith",
    "Attribute", "AugAssign", "BinOp", "Call", "ClassDef", "Compare", "Constant",
    "Delete", "DictComp", "Div", "ExceptHandler", "For", "FormattedValue",
    "FunctionDef", "GeneratorExp", "Global", "Import", "ImportFrom", "In", "Is",
    "IsNot", "Lambda", "ListComp", "Load", "Mod", "Module", "Name", "NamedExpr",
    "Nonlocal", "Pass", "Pow", "Raise", "SetComp", "Starred", "Store", "StringIO",
    "Subscript", "__init__", "__name__", "add", "add_argument", "alias", "append",
    "arg", "args", "as_posix", "asname", "attr", "basename", "bases", "bit_length",
    "body", "combinations", "combinations_with_replacement", "count", "ctx", "decode",
    "decorator_list", "deepcopy", "defaults", "denominator", "dont_write_bytecode",
    "dumps", "elt", "emit_verdict", "encode", "endswith", "exc", "exists", "expanduser", "fault_test",
    "findall", "format_spec", "fullmatch", "func", "generators", "get", "getvalue",
    "grade_verdict", "group", "hexdigest", "id", "ifs", "insert", "is_dir", "is_file",
    "is_symlink", "items", "iter", "iter_child_nodes", "iterdir", "join", "joinpath",
    "key", "keys", "keyword", "keywords", "kind", "kw_defaults", "kwarg", "kwonlyargs",
    "level", "lineno", "loads", "main", "message", "module", "name", "names",
    "numerator", "op", "ops", "out_verdict", "parent", "parents", "parse",
    "parse_args", "parse_strict_json", "path", "posonlyargs", "product", "read_bytes",
    "relative_to", "replace", "resolve", "rglob", "samefile", "setdefault", "sha256",
    "split", "startswith", "stdout", "strip", "target", "targets", "update", "value",
    "values", "vararg", "walk", "write", "write_bytes",
))
ALLOWED_UNBOUND_GEN = frozenset((
    "Exception", "SystemExit", "__file__", "__name__", "abs", "all", "any", "bin",
    "bool", "dict", "divmod", "enumerate", "int", "len", "list", "max", "min", "next",
    "range", "set", "sorted", "str", "sum", "tuple", "zip",
))
ALLOWED_UNBOUND_VER = frozenset((
    "Exception", "SyntaxError", "SystemExit", "UnicodeDecodeError", "ValueError",
    "__file__", "__name__", "abs", "all", "any", "bin", "bool", "dict", "divmod",
    "enumerate", "frozenset", "int", "isinstance", "len", "list", "max", "min", "next",
    "range", "reversed", "set", "sorted", "str", "sum", "super", "tuple", "type", "zip",
))
ALL_PYTHON_BUILTINS = frozenset((
    "ArithmeticError", "AssertionError", "AttributeError", "BaseException",
    "BaseExceptionGroup", "BlockingIOError", "BrokenPipeError", "BufferError",
    "BytesWarning", "ChildProcessError", "ConnectionAbortedError",
    "ConnectionError", "ConnectionRefusedError", "ConnectionResetError",
    "DeprecationWarning", "EOFError", "Ellipsis", "EncodingWarning",
    "EnvironmentError", "Exception", "ExceptionGroup", "FileExistsError",
    "FileNotFoundError", "FloatingPointError", "FutureWarning", "GeneratorExit",
    "IOError", "ImportError", "ImportWarning", "IndentationError", "IndexError",
    "InterruptedError", "IsADirectoryError", "KeyError", "KeyboardInterrupt",
    "LookupError", "MemoryError", "ModuleNotFoundError", "NameError",
    "NotADirectoryError", "NotImplemented", "NotImplementedError", "OSError",
    "OverflowError", "PendingDeprecationWarning", "PermissionError",
    "ProcessLookupError", "PythonFinalizationError", "RecursionError",
    "ReferenceError", "ResourceWarning", "RuntimeError", "RuntimeWarning",
    "StopAsyncIteration", "StopIteration", "SyntaxError", "SyntaxWarning",
    "SystemError", "SystemExit", "TabError", "TimeoutError", "TypeError",
    "UnboundLocalError", "UnicodeDecodeError", "UnicodeEncodeError",
    "UnicodeError", "UnicodeTranslateError", "UnicodeWarning", "UserWarning",
    "ValueError", "Warning", "ZeroDivisionError", "_IncompleteInputError",
    "__build_class__", "__debug__", "__doc__", "__import__", "__loader__",
    "__name__", "__package__", "__spec__", "abs", "aiter", "all", "anext",
    "any", "ascii", "bin", "bool", "breakpoint", "bytearray", "bytes",
    "callable", "chr", "classmethod", "compile", "complex", "copyright",
    "credits", "delattr", "dict", "dir", "divmod", "enumerate", "eval", "exec",
    "exit", "filter", "float", "format", "frozenset", "getattr", "globals",
    "hasattr", "hash", "help", "hex", "id", "input", "int", "isinstance",
    "issubclass", "iter", "len", "license", "list", "locals", "map", "max",
    "memoryview", "min", "next", "object", "oct", "open", "ord", "pow", "print",
    "property", "quit", "range", "repr", "reversed", "round", "set", "setattr",
    "slice", "sorted", "staticmethod", "str", "sum", "super", "tuple", "type",
    "vars", "zip",
))
ALL_TRACKED_MODS = frozenset(ALLOWED_MOD_ATTRS_VER.keys())
BANNED_WORDS = frozenset(
    (
        "pow", "__builtins__", "__import__", "getattr", "setattr", "delattr", "eval", "exec",
        "compile", "globals", "locals", "vars", "modules", "literal_eval", "stat", "lstat",
        "st_mtime", "st_atime", "st_ctime", "float_info", "QUOTE_NONNUMERIC", "from_float",
        "find_spec", "module_from_spec", "float", "complex", "truediv", "itruediv",
        "__truediv__", "__rtruediv__", "__itruediv__", "__float__", "__complex__", "__pow__",
        "__rpow__", "__ipow__", "sqrt", "fromhex", "load", "JSONDecoder", "raw_decode",
        "scanstring", "getmtime", "getatime", "getctime", "getswitchinterval", "getloadavg",
        "__getattribute__", "__class__", "__mro__", "__bases__", "__code__", "__dict__", "__globals__", "__subclasses__",
    )
)
GUARDED_NAMES = ("_reject_json_float", "_reject_json_const", "VerifyError")


def _bound_names(node: Any) -> list:
    if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
        return [node.id]
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        return [node.name]
    if isinstance(node, ast.arg):
        return [node.arg]
    if isinstance(node, ast.alias):
        return [node.asname or node.name]
    if isinstance(node, (ast.Global, ast.Nonlocal)):
        return list(node.names)
    if isinstance(node, ast.ExceptHandler) and node.name:
        return [node.name]
    return []


def _identifiers(node: Any) -> list:
    out = list(_bound_names(node))
    if isinstance(node, ast.Name):
        out.append(node.id)
    if isinstance(node, ast.Attribute):
        out.append(node.attr)
    if isinstance(node, ast.keyword) and node.arg:
        out.append(node.arg)
    if isinstance(node, ast.alias):
        out += node.name.split(".")
    if isinstance(node, ast.ImportFrom) and node.module:
        out += node.module.split(".")
    return out


def _collect_scope_bindings(stmts: list, module_level: bool) -> set:
    out = set()

    def walk_scope(nd: Any) -> None:
        if isinstance(nd, (ast.FunctionDef, ast.ClassDef)):
            out.add(nd.name)
            return
        if isinstance(nd, (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            return
        if isinstance(nd, ast.Import):
            for al in nd.names:
                out.add(al.asname or al.name.split(".", 1)[0])
            return
        if isinstance(nd, ast.ImportFrom):
            for al in nd.names:
                out.add(al.asname or al.name)
            return
        if module_level:
            return
        if isinstance(nd, ast.ExceptHandler) and nd.name is not None:
            out.add(nd.name)
        if type(nd).__name__ == "AnnAssign":
            if nd.value is not None:
                for x in ast.walk(nd.target):
                    if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load):
                        out.add(x.id)
            return
        if isinstance(nd, ast.Name) and not isinstance(nd.ctx, ast.Load):
            out.add(nd.id)
        for ch in ast.iter_child_nodes(nd):
            walk_scope(ch)

    for st in stmts:
        walk_scope(st)
    return out


def _check_lexical_scopes(mod_tree: Any, allowed_unbound: frozenset, profile: str) -> None:
    """Sequential lexical scope checker (no file-wide or forward-ref builtin leakage)."""

    def target_names(tg: Any) -> set:
        return {x.id for x in ast.walk(tg) if isinstance(x, ast.Name) and not isinstance(x.ctx, ast.Load)}

    def check_node(nd: Any, visible: frozenset) -> None:
        if isinstance(nd, ast.Module):
            mod_vis = set(visible) | _collect_scope_bindings(nd.body, True)
            for st in nd.body:
                cur = frozenset(mod_vis)
                if isinstance(st, ast.Assign):
                    check_node(st.value, cur)
                    for tg in st.targets:
                        check_node(tg, cur)
                        mod_vis = mod_vis | target_names(tg)
                elif type(st).__name__ == "AnnAssign":
                    require(st.value is not None, "AST_CLOSED_WORLD", f"bare AnnAssign in {profile}:{st.lineno}")
                    check_node(st.value, cur)
                    check_node(st.target, cur)
                    mod_vis = mod_vis | target_names(st.target)
                else:
                    check_node(st, cur)
            return
        if isinstance(nd, ast.FunctionDef):
            for d_nd in nd.args.defaults:
                check_node(d_nd, visible)
            for d_nd in nd.args.kw_defaults:
                if d_nd is not None:
                    check_node(d_nd, visible)
            params = {a.arg for a in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs)}
            if nd.args.vararg is not None:
                params.add(nd.args.vararg.arg)
            if nd.args.kwarg is not None:
                params.add(nd.args.kwarg.arg)
            fn_vis = visible | params | _collect_scope_bindings(nd.body, False)
            for st in nd.body:
                check_node(st, fn_vis)
            return
        if isinstance(nd, ast.ClassDef):
            for b_nd in nd.bases:
                check_node(b_nd, visible)
            for kw in nd.keywords:
                check_node(kw.value, visible)
            cls_vis = visible | _collect_scope_bindings(nd.body, False)
            for st in nd.body:
                check_node(st, visible if isinstance(st, ast.FunctionDef) else cls_vis)
            return
        if isinstance(nd, ast.Lambda):
            for d_nd in nd.args.defaults:
                check_node(d_nd, visible)
            for d_nd in nd.args.kw_defaults:
                if d_nd is not None:
                    check_node(d_nd, visible)
            params = {a.arg for a in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs)}
            if nd.args.vararg is not None:
                params.add(nd.args.vararg.arg)
            if nd.args.kwarg is not None:
                params.add(nd.args.kwarg.arg)
            check_node(nd.body, visible | params)
            return
        if isinstance(nd, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            cur = visible
            for idx, gen in enumerate(nd.generators):
                check_node(gen.iter, visible if idx == 0 else cur)
                t_names = {x.id for x in ast.walk(gen.target) if isinstance(x, ast.Name)}
                cur = cur | t_names
                for if_e in gen.ifs:
                    check_node(if_e, cur)
            if isinstance(nd, ast.DictComp):
                check_node(nd.key, cur)
                check_node(nd.value, cur)
            else:
                check_node(nd.elt, cur)
            return
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load):
            require(nd.id in visible or nd.id in allowed_unbound, "AST_CLOSED_WORLD",
                    f"unbound name {nd.id!r} in {profile}:{nd.lineno}")
            return
        for ch in ast.iter_child_nodes(nd):
            check_node(ch, visible)

    check_node(mod_tree, frozenset())


def guard_source(text: str, profile: str = "snippet") -> dict:
    """Closed-world AST guard refusing floats, division, powers, mod-ops, dynamic access and escapes."""
    require("\r" not in text, "AST_CRLF")
    require(profile in ("snippet", "generate_i2_witnesses.py", "verify_i2_topid.py"), "AST_CLOSED_WORLD", profile)
    try:
        tree = ast.parse(text)
    except SyntaxError:
        raise VerifyError("AST_SYNTAX", "source does not parse") from None

    parent_map: dict = {}
    node_count = 0
    for par in ast.walk(tree):
        node_count += 1
        for ch in ast.iter_child_nodes(par):
            parent_map[ch] = par

    is_full = profile != "snippet"
    is_ver = profile == "verify_i2_topid.py"
    allowed_imp = ALLOWED_IMP_VER if is_ver else ALLOWED_IMP_GEN
    allowed_from = ALLOWED_FROM_VER if is_ver else ALLOWED_FROM_GEN
    allowed_mod_attrs = ALLOWED_MOD_ATTRS_VER if is_ver else ALLOWED_MOD_ATTRS_GEN
    allowed_attrs = ALLOWED_ATTRS_VER if is_ver else ALLOWED_ATTRS_GEN
    allowed_unbound = ALLOWED_UNBOUND_VER if is_ver else ALLOWED_UNBOUND_GEN
    forbidden_builtins = ALL_PYTHON_BUILTINS - allowed_unbound

    def in_func(nd: Any, fname: str) -> bool:
        cur = parent_map.get(nd)
        while cur is not None:
            if isinstance(cur, ast.FunctionDef) and cur.name == fname:
                return True
            cur = parent_map.get(cur)
        return False

    uses_loads = False
    class_defs = 0
    ast_parse_calls = 0
    run_guard_calls = 0
    live_guard_calls = 0
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "AST_ASSERT")
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            tag = "AST_AUG_DIV_POW" if isinstance(node, ast.AugAssign) else "AST_DIV"
            require(not isinstance(node.op, ast.Div), tag)
            tag = "AST_AUG_DIV_POW" if isinstance(node, ast.AugAssign) else "AST_POW"
            require(not isinstance(node.op, ast.Pow), tag)
            require(not isinstance(node.op, ast.Mod), "AST_MOD", "mod operator forbidden; use imod")
        if isinstance(node, ast.Constant):
            require(type(node.value).__name__ not in ("float", "complex"), "AST_FLOAT_LITERAL")
            if is_full and type(node.value).__name__ in ("str", "bytes"):
                raw_b = node.value.encode("utf-8") if isinstance(node.value, str) else node.value
                if 37 in raw_b:
                    require(is_ver and in_func(node, "verify_r9_ast_regressions"),
                            "AST_CLOSED_WORLD", "percent literal forbidden")
        if isinstance(node, ast.FormattedValue):
            require(node.format_spec is None, "AST_CLOSED_WORLD", "f-string format_spec forbidden")
        if isinstance(node, ast.keyword):
            require(node.arg is not None, "AST_STAR_KWARGS")
            require(node.arg != "quoting", "AST_QUOTING")
        if isinstance(node, ast.Starred):
            require(False, "AST_STAR_KWARGS", "*args unpacking forbidden")
        if isinstance(node, ast.Import):
            for alias in node.names:
                require(alias.name in ALLOWED_PY_IMPORTS, "AST_IMPORT", alias.name)
                require(alias.name != "json" or alias.asname is None, "AST_IMPORT", "aliased json")
                if is_full:
                    require((alias.name, alias.asname) in allowed_imp, "AST_IMPORT", alias.name)
                    require(alias.asname not in forbidden_builtins, "AST_BANNED_NAME", str(alias.asname))
        if isinstance(node, ast.ImportFrom):
            require(node.module in ALLOWED_PY_FROM_MODULES and node.level == 0, "AST_IMPORT", str(node.module))
            require(all(a.name != "*" for a in node.names), "AST_IMPORT", "wildcard")
            if is_full:
                require(node.module in allowed_from, "AST_IMPORT", str(node.module))
                for alias in node.names:
                    require(alias.asname is None and alias.name in allowed_from[node.module],
                            "AST_IMPORT", f"{node.module}.{alias.name}")
        for word in _identifiers(node):
            require(word not in BANNED_WORDS, "AST_BANNED_NAME", word)
        if isinstance(node, ast.Attribute):
            direct = isinstance(node.value, ast.Name) and node.value.id == "json"
            if direct:
                require(node.attr in ("loads", "dumps"), "AST_JSON_DECODER", node.attr)
            if node.attr == "loads":
                par = parent_map.get(node)
                require(direct and isinstance(par, ast.Call) and par.func is node,
                        "AST_JSON_DECODER", "loads must be called directly")
                if is_full:
                    require(is_ver, "AST_JSON_DECODER", "json.loads forbidden in generator")
                uses_loads = True
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "loads":
            kw = {k.arg: k.value for k in node.keywords}
            require(
                len(node.args) == 1 and set(kw) - {"object_pairs_hook"} == {"parse_float", "parse_constant"},
                "AST_JSON_DECODER", "keywords",
            )
            for key, wanted in (("parse_float", "_reject_json_float"), ("parse_constant", "_reject_json_const")):
                require(isinstance(kw[key], ast.Name) and kw[key].id == wanted, "AST_JSON_DECODER", key)
        if isinstance(node, ast.Name) and node.id == "json":
            par = parent_map.get(node)
            require(isinstance(par, ast.Attribute) and par.value is node,
                    "AST_JSON_DECODER", "json must not be passed around")
        require("json" not in _bound_names(node) or isinstance(node, ast.alias),
                "AST_JSON_DECODER", "json rebound")

        if is_full:
            require(
                not isinstance(node, (ast.AsyncFunctionDef, ast.AsyncFor, ast.AsyncWith,
                                      ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Delete))
                and type(node).__name__ not in ("Match", "TemplateStr", "Interpolation"),
                "AST_CLOSED_WORLD", type(node).__name__,
            )
            if type(node).__name__ == "AnnAssign":
                require(node.value is not None, "AST_CLOSED_WORLD", "bare AnnAssign forbidden")
            if isinstance(node, ast.ClassDef):
                class_defs += 1
                expected_cls = "VerifyError" if is_ver else "GenerateError"
                ok_cls = (
                    node in tree.body and node.name == expected_cls
                    and len(node.bases) == 1 and isinstance(node.bases[0], ast.Name)
                    and node.bases[0].id == "Exception"
                    and len(node.keywords) == 0 and len(node.decorator_list) == 0
                )
                if not is_ver:
                    ok_cls = ok_cls and len(node.body) == 1 and isinstance(node.body[0], ast.Pass)
                else:
                    ok_cls = (ok_cls and len(node.body) == 1
                              and isinstance(node.body[0], ast.FunctionDef) and node.body[0].name == "__init__")
                require(ok_cls, "AST_CLOSED_WORLD", "disallowed class def")
            if isinstance(node, ast.FunctionDef):
                require(len(node.decorator_list) == 0, "AST_CLOSED_WORLD", "decorator forbidden")
                require(node.args.vararg is None and node.args.kwarg is None,
                        "AST_STAR_KWARGS", "vararg/kwarg forbidden")
                require(node.name not in ALL_TRACKED_MODS and node.name not in forbidden_builtins,
                        "AST_CLOSED_WORLD", node.name)
                if is_ver and node in tree.body and node.name == "guard_source":
                    tree_writes = 0
                    for sub in ast.walk(node):
                        if isinstance(sub, ast.Subscript) and not isinstance(sub.ctx, ast.Load):
                            require(isinstance(sub.value, ast.Name) and sub.value.id == "parent_map"
                                    and isinstance(sub.ctx, ast.Store),
                                    "AST_CLOSED_WORLD", "subscript write in guard_source")
                        if isinstance(sub, ast.Name) and sub.id in ("text", "profile") and not isinstance(sub.ctx, ast.Load):
                            require(False, "AST_CLOSED_WORLD", "guard_source param rebound")
                        if isinstance(sub, ast.Name) and sub.id == "tree" and not isinstance(sub.ctx, ast.Load):
                            spar = parent_map.get(sub)
                            tree_writes += 1
                            require(
                                isinstance(sub.ctx, ast.Store) and isinstance(spar, ast.Assign)
                                and len(spar.targets) == 1 and spar.targets[0] is sub
                                and isinstance(spar.value, ast.Call)
                                and isinstance(spar.value.func, ast.Attribute)
                                and isinstance(spar.value.func.value, ast.Name)
                                and spar.value.func.value.id == "ast"
                                and spar.value.func.attr == "parse",
                                "AST_CLOSED_WORLD", "tampered tree = ast.parse(text)",
                            )
                        if isinstance(sub, ast.Name) and sub.id == "tree" and isinstance(sub.ctx, ast.Load):
                            tpar = parent_map.get(sub)
                            gtpar = parent_map.get(tpar) if tpar is not None else None
                            ok_t = (
                                (isinstance(tpar, ast.Call) and isinstance(tpar.func, ast.Attribute)
                                 and isinstance(tpar.func.value, ast.Name) and tpar.func.value.id == "ast"
                                 and tpar.func.attr == "walk" and len(tpar.args) == 1 and len(tpar.keywords) == 0
                                 and tpar.args[0] is sub
                                 and isinstance(gtpar, ast.For) and gtpar.iter is tpar)
                                or (isinstance(tpar, ast.Call) and isinstance(tpar.func, ast.Name)
                                    and tpar.func.id == "_check_lexical_scopes" and tpar.args[0] is sub)
                                or (isinstance(tpar, ast.Attribute) and tpar.value is sub and tpar.attr == "body"
                                    and ((isinstance(gtpar, ast.Compare) and len(gtpar.ops) == 1
                                          and isinstance(gtpar.ops[0], ast.In))
                                         or (isinstance(gtpar, ast.For) and gtpar.iter is tpar)))
                            )
                            require(ok_t, "AST_CLOSED_WORLD", "disallowed tree access in guard_source")
                    require(tree_writes == 1, "AST_CLOSED_WORLD", "tree write count")
            if isinstance(node, ast.Lambda):
                require(node.args.vararg is None and node.args.kwarg is None,
                        "AST_STAR_KWARGS", "lambda vararg/kwarg forbidden")
            if isinstance(node, ast.arg):
                require(node.arg not in ALL_TRACKED_MODS and node.arg not in forbidden_builtins,
                        "AST_CLOSED_WORLD", node.arg)
            if isinstance(node, ast.ExceptHandler) and node.name is not None:
                require(node.name not in ALL_TRACKED_MODS and node.name not in forbidden_builtins
                        and node.name not in GUARDED_NAMES, "AST_CLOSED_WORLD", node.name)
            if isinstance(node, ast.Name):
                require(node.id not in forbidden_builtins, "AST_BANNED_NAME", node.id)
                if not isinstance(node.ctx, ast.Load):
                    require(node.id not in ALL_TRACKED_MODS and node.id not in GUARDED_NAMES,
                            "AST_CLOSED_WORLD", node.id)
                if node.id == "str":
                    par = parent_map.get(node)
                    if isinstance(par, ast.Call) and par.func is node:
                        require(len(par.args) == 1 and len(par.keywords) == 0,
                                "AST_CLOSED_WORLD", "only 1-arg str(x) allowed")
                if node.id == "type":
                    par = parent_map.get(node)
                    require(is_ver and isinstance(par, ast.Call) and par.func is node
                            and len(par.args) == 1 and len(par.keywords) == 0,
                            "AST_CLOSED_WORLD", "only 1-arg type(x) allowed")
                    require(all(not (isinstance(x, ast.Name) and x.id == "type") for x in ast.walk(par.args[0])),
                            "AST_CLOSED_WORLD", "nested type() forbidden")
                    gpar = parent_map.get(par)
                    ok_type = (
                        (isinstance(gpar, ast.Compare) and len(gpar.ops) == 1
                         and isinstance(gpar.ops[0], (ast.Is, ast.IsNot)))
                        or (isinstance(gpar, ast.Attribute) and gpar.value is par and gpar.attr == "__name__")
                    )
                    require(ok_type, "AST_CLOSED_WORLD", "type(x) only in is/is not or .__name__")
                if node.id in ALL_TRACKED_MODS:
                    par = parent_map.get(node)
                    if node.id == "counterfactual_harness" and in_func(node, "load_harness"):
                        pass
                    else:
                        require(isinstance(node.ctx, ast.Load) and node.id in allowed_mod_attrs
                                and isinstance(par, ast.Attribute) and par.value is node
                                and par.attr in allowed_mod_attrs[node.id],
                                "AST_CLOSED_WORLD", f"module access {node.id}")
                        if node.id == "ast" and par.attr == "parse":
                            gpar = parent_map.get(par)
                            require(is_ver and isinstance(gpar, ast.Call) and gpar.func is par
                                    and len(gpar.args) == 1 and len(gpar.keywords) == 0
                                    and isinstance(gpar.args[0], ast.Name) and gpar.args[0].id == "text"
                                    and in_func(gpar, "guard_source"),
                                    "AST_CLOSED_WORLD", "disallowed ast.parse call")
                            ast_parse_calls += 1
                        if node.id == "os":
                            gpar = parent_map.get(par)
                            require(isinstance(gpar, ast.Attribute) and gpar.value is par
                                    and gpar.attr in ("basename", "expanduser", "samefile"),
                                    "AST_CLOSED_WORLD", "disallowed os.path attr")
                if is_ver and node.id == "guard_source" and isinstance(node.ctx, ast.Load):
                    par = parent_map.get(node)
                    if not (in_func(node, "fault_table") or in_func(node, "verify_r9_ast_regressions")):
                        require(
                            in_func(node, "run_guard") and isinstance(par, ast.Call) and par.func is node
                            and len(par.args) == 2 and len(par.keywords) == 0
                            and isinstance(par.args[0], ast.Call)
                            and isinstance(par.args[0].func, ast.Attribute)
                            and isinstance(par.args[0].func.value, ast.Name)
                            and par.args[0].func.value.id == "source"
                            and par.args[0].func.attr == "decode"
                            and isinstance(par.args[1], ast.Name) and par.args[1].id == "name",
                            "AST_CLOSED_WORLD", "tampered live guard_source call",
                        )
                        live_guard_calls += 1
                if is_ver and node.id == "run_guard" and isinstance(node.ctx, ast.Load):
                    par = parent_map.get(node)
                    require(isinstance(par, ast.Call) and par.func is node
                            and len(par.args) == 1 and len(par.keywords) == 0
                            and isinstance(par.args[0], ast.Name) and par.args[0].id == "ctx"
                            and (in_func(node, "verify_all") or in_func(node, "run_faults")),
                            "AST_CLOSED_WORLD", "tampered run_guard call")
                    run_guard_calls += 1
            if isinstance(node, ast.Attribute):
                require(node.attr in allowed_attrs, "AST_CLOSED_WORLD", f"disallowed attr .{node.attr}")
                if not isinstance(node.ctx, ast.Load):
                    apar = parent_map.get(node)
                    ok_w = (
                        is_ver and isinstance(node.ctx, ast.Store) and isinstance(apar, ast.Assign)
                        and len(apar.targets) == 1 and apar.targets[0] is node
                        and (
                            (apar in tree.body and isinstance(node.value, ast.Name)
                             and node.value.id == "sys" and node.attr == "dont_write_bytecode"
                             and isinstance(apar.value, ast.Constant) and apar.value.value is True)
                            or (in_func(node, "__init__") and isinstance(node.value, ast.Name)
                                and node.value.id == "self" and node.attr in ("kind", "message"))
                            or (in_func(node, "cli_grade") and isinstance(node.value, ast.Name)
                                and node.value.id == "sys" and node.attr == "stdout"
                                and isinstance(apar.value, ast.Name) and apar.value.id in ("buffer", "saved"))
                        )
                    )
                    require(ok_w, "AST_CLOSED_WORLD", f"attribute write .{node.attr} forbidden")
                if node.attr == "decode":
                    par = parent_map.get(node)
                    require(isinstance(par, ast.Call) and par.func is node
                            and len(par.args) == 1 and len(par.keywords) == 0
                            and isinstance(par.args[0], ast.Constant) and par.args[0].value == "utf-8",
                            "AST_CLOSED_WORLD", "only .decode('utf-8') allowed")
                if node.attr == "insert":
                    require(is_ver and in_func(node, "load_harness")
                            and isinstance(node.value, ast.Attribute)
                            and isinstance(node.value.value, ast.Name) and node.value.value.id == "sys"
                            and node.value.attr == "path",
                            "AST_CLOSED_WORLD", "only sys.path.insert in load_harness allowed")
                if node.attr == "parse_strict_json":
                    par = parent_map.get(node)
                    ekws = [kw for kw in par.keywords if kw.arg == "exact"] if isinstance(par, ast.Call) else []
                    require(is_ver and isinstance(par, ast.Call) and par.func is node
                            and len(ekws) == 1 and isinstance(ekws[0].value, ast.Constant)
                            and ekws[0].value.value is True,
                            "AST_CLOSED_WORLD", "parse_strict_json must pass exact=True")
                if node.attr == "body":
                    par = parent_map.get(node)
                    ok_body = (
                        (isinstance(par, ast.Compare) and len(par.ops) == 1 and isinstance(par.ops[0], ast.In))
                        or (isinstance(par, ast.For) and par.iter is node)
                        or (isinstance(par, ast.Call) and isinstance(par.func, ast.Name)
                            and par.func.id in ("len", "_collect_scope_bindings", "check_node"))
                        or (isinstance(par, ast.Subscript) and isinstance(par.ctx, ast.Load))
                    )
                    require(ok_body, "AST_CLOSED_WORLD", "disallowed .body access")

    if uses_loads:
        for name in GUARDED_NAMES:
            top = []
            for n in tree.body:
                if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name:
                    top.append(n)
            bindings = 0
            for n in ast.walk(tree):
                bindings += _bound_names(n).count(name)
            require(len(top) == 1 and bindings == 1, "AST_REJECT_REBIND", name)
            require(not top[0].decorator_list, "AST_REJECT_REBIND", name)
            if name != "VerifyError":
                require(
                    isinstance(top[0], ast.FunctionDef) and len(top[0].body) == 1
                    and isinstance(top[0].body[0], ast.Raise)
                    and isinstance(top[0].body[0].exc, ast.Call)
                    and isinstance(top[0].body[0].exc.func, ast.Name)
                    and top[0].body[0].exc.func.id == "VerifyError",
                    "AST_REJECT_REBIND", name,
                )
    if is_full:
        _check_lexical_scopes(tree, allowed_unbound, profile)
        require(class_defs == 1, "AST_CLOSED_WORLD", "class def count")
        if is_ver:
            require(ast_parse_calls == 1 and live_guard_calls == 1 and run_guard_calls == 2,
                    "AST_CLOSED_WORLD", "verifier guard call counts")
        else:
            require(ast_parse_calls == 0 and not uses_loads, "AST_CLOSED_WORLD", "verifier-only call in generator")
    return {"nodes": node_count, "json_loads_used": uses_loads}


def host_needles() -> list:
    slash = "\x2f"
    needles = [slash + "Us" + "ers" + slash, slash + "ho" + "me" + slash]
    home = os.path.basename(os.path.expanduser("~"))
    if len(home) > 3 and home not in ("root", "runner"):
        needles.append(home)
    return needles


def check_text_hygiene(raw: Any, prose: bool) -> None:
    require(b"\r" not in raw, "HYGIENE_CRLF")
    require(raw == b"" or raw.endswith(b"\n"), "HYGIENE_NO_LF")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise VerifyError("HYGIENE_UTF8", "not UTF-8") from None
    require(all(n not in text for n in host_needles()), "HYGIENE_HOST_PATH")
    require(not prose or "\u2014" not in text, "HYGIENE_EM_DASH")


# -------------------------------------------------------------------- inventory

DATA_JSON = (
    "i2_ant_router_log.json", "i2_circuit_census.json", "i2_facial_4_2.json", "i2_feasible_5_2.json",
    "i2_gray_cycles.json", "i2_lifted_squares.json", "i2_partitions_3_1.json", "i2_rays.json",
    "i2_repair_tables.json", "i2_spectrum.json", "i2_tandem_provenance.json", "i2_verdict.json",
    "i2_witness_3_1.json",
)
DATA_OTHER = ("i2_circuit_census.csv", "i2_lean_axioms_receipt.txt")
SRC_FILES = ("generate_i2_witnesses.py", "verify_i2_topid.py")

PINNED_VENDOR_SHA256 = {
    "LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "py.typed": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}


TOP_FILES = ("README.md", "THEOREM_AND_PROOFS.md", "r4.sh")
LEAN_MODULES = (
    "Affine", "Arrays", "Circuits", "Conservation", "Cube", "Events", "Explicit", "FirstGap", "GrayCycle",
    "Rays", "Repair", "SecondGap", "TwoLabel",
)
LEAN_FILES = tuple(
    ["Check.lean", "KernelAudit.lean", "TopIdObstructions.lean"]
    + ["TopIdObstructions/" + n + ".lean" for n in LEAN_MODULES]
    + ["lake-manifest.json", "lakefile.toml", "lean-toolchain"]
)
VERDICT_NAME = "data/i2_verdict.json"


def expected_inventory() -> list:
    """Every file of the bundle except SHA256SUMS itself."""
    out = list(TOP_FILES)
    out += ["data/" + n for n in DATA_JSON + DATA_OTHER]
    out += ["lean/" + n for n in LEAN_FILES]
    out += ["src/" + n for n in SRC_FILES]
    out += ["vendor/counterfactual_harness/" + n for n in PINNED_VENDOR_SHA256]
    return sorted(out)


def check_inputs(root: Path, names: list) -> None:
    """A missing or blank input is reported before anything is parsed."""
    for name in names:
        path = root.joinpath(name)
        require(path.is_file(), NO_INPUT, name + " is missing")
        require(path.read_bytes().strip() != b"", NO_INPUT, name + " is empty")


def read_inventory(root: Path) -> list:
    lake = root.joinpath("lean", ".lake")
    require(not lake.exists() and not lake.is_symlink(), "INVENTORY_BUILD_DIR", "remove lean/.lake first")
    found = []
    folders = []
    for path in root.rglob("*"):
        name = path.relative_to(root).as_posix()
        require(not path.is_symlink(), "INVENTORY_SYMLINK", name)
        if path.is_dir():
            folders.append(name)
        elif name != "SHA256SUMS":
            found.append(name)
    implied = {p.as_posix() for name in expected_inventory() for p in Path(name).parents} - {"."}
    require(sorted(folders) == sorted(implied), "INVENTORY_DIR", "directory set differs")
    return sorted(found)


def validate_inventory(found: list) -> dict:
    require(found == expected_inventory(), "INVENTORY_MISMATCH", "file set differs")
    return {"files": len(found)}


def validate_manifest(raw: Any, blobs: dict) -> dict:
    """SHA256SUMS lists every other file once, in byte order, with its true digest."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise VerifyError("MANIFEST_UTF8", "SHA256SUMS is not UTF-8") from None
    require("\r" not in text and text.endswith("\n"), "MANIFEST_LINE_END")
    listed = []
    for line in text[:-1].split("\n"):
        require(re.fullmatch("[0-9a-f]{64}  [A-Za-z0-9_][A-Za-z0-9_./-]*", line) is not None, "MANIFEST_LINE")
        listed.append((line[66:], line[:64]))
    require([name for name, _ in listed] == sorted(blobs), "MANIFEST_FILE_SET", "listed files differ")
    for name, digest in listed:
        require(sha(blobs[name]) == digest, "MANIFEST_DIGEST", name)
    return {"files": len(listed)}


def validate_vendor(blobs: dict) -> dict:
    require(sorted(blobs) == sorted(PINNED_VENDOR_SHA256), "VENDOR_FILE_SET")
    for name in sorted(blobs):
        require(sha(blobs[name]) == PINNED_VENDOR_SHA256[name], "VENDOR_DIGEST", name)
    return {"files": len(blobs), "all_digests_match": True}


# ---------------------------------------------------------------- README, Lean


def validate_readme(raw: Any) -> dict:
    require(b"\r" not in raw and raw.endswith(b"\n"), "README_FORMAT")
    require(sha(raw) == README_SHA256, "README_PIN", "README.md differs from the pinned bytes")
    return {"sha256": sha(raw)}


def check_readme(root: Path) -> dict:
    path = root.joinpath("README.md")
    require(path.is_file() and not path.is_symlink(), "README_MISSING")
    return validate_readme(path.read_bytes())


ALLOWED_AXIOMS = frozenset(("propext", "Quot.sound"))
FORBIDDEN_AXIOM_WORDS = ("Classical.choice", "sorryAx", "ofReduceBool", "trustCompiler")
MIN_THEOREM_LINES = 436


def validate_receipt_text(text: str) -> dict:
    require("\r" not in text, "RECEIPT_CRLF")
    tail = "leanchecker_fresh_exit=0\n"
    require(text.endswith("\n" + tail), "RECEIPT_EXIT_LINE")
    for word in FORBIDDEN_AXIOM_WORDS:
        require(word not in text, "RECEIPT_FORBIDDEN_AXIOM", word)
    entries: list = []
    for line in text[: -len(tail)].split("\n")[:-1]:
        if line.startswith("'"):
            entries.append(line)
        else:
            require(bool(entries) and entries[-1].count("[") > entries[-1].count("]"), "RECEIPT_LINE_FORMAT")
            entries[-1] = entries[-1] + " " + line.strip()
    names = set()
    used = set()
    free = 0
    for entry in entries:
        found = re.fullmatch(r"'(.+)' (depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)", entry)
        require(found is not None, "RECEIPT_LINE_FORMAT")
        require(found.group(1) not in names, "RECEIPT_DUPLICATE_NAME")
        names.add(found.group(1))
        if found.group(3) is None:
            free += 1
            continue
        axioms = [a.strip() for a in found.group(3).split(",")]
        require(all(a in ALLOWED_AXIOMS for a in axioms), "RECEIPT_AXIOM_SET")
        used.update(axioms)
    require(len(entries) >= MIN_THEOREM_LINES, "RECEIPT_TOO_SHORT")
    return {"theorem_lines": len(entries), "axiom_free": free, "axioms_used": sorted(used)}


def validate_receipt_pin(raw: Any) -> dict:
    require(sha(raw) == LEAN_RECEIPT_SHA256, "RECEIPT_PIN", "receipt differs from the pinned bytes")
    return {"sha256": sha(raw)}


def check_lean_receipt(root: Path) -> dict:
    path = root.joinpath("data", "i2_lean_axioms_receipt.txt")
    require(path.is_file() and not path.is_symlink(), "RECEIPT_MISSING")
    raw = path.read_bytes()
    check_text_hygiene(raw, False)
    out = validate_receipt_text(raw.decode("utf-8"))
    out.update(validate_receipt_pin(raw))
    return out


def receipt_names(text: str) -> list:
    """Theorem names in the order in which the receipt lists them."""
    return re.findall(r"(?m)^'(.+?)' (?:depends|does)", text)


LEAN_TREE_SHA256 = "0d10e5364a4c05a696e363a7cc15dce718e8edffa2144fc0604d1fc79aeb66ae"
LEAN_BANNED = frozenset((
    "sorry", "sorryAx", "admit", "axiom", "Classical", "choice", "native_decide", "ofReduceBool", "unsafe",
    "partial", "opaque", "implemented_by", "implementedBy", "extern", "Float", "set_option", "macro",
    "macro_rules", "elab", "elab_rules", "syntax", "notation", "run_cmd", "initialize", "csimp", "simproc",
    "include_str", "Lean", "Mathlib", "Std", "Batteries",
))
LAKE_CONFIG = (
    'name = "topid_obstructions"', 'version = "0.1.0"', 'defaultTargets = ["TopIdObstructions"]',
    'moreLeanArgs = ["-DwarningAsError=true"]',
    "[leanOptions]", "autoImplicit = false",
    "[[lean_lib]]", 'name = "TopIdObstructions"', 'moreLeanArgs = ["-DwarningAsError=true"]',
    "[[lean_lib]]", 'name = "Audit"', 'roots = ["Check", "KernelAudit"]',
    'moreLeanArgs = ["-DwarningAsError=true"]',
)


def strip_lean_comments(text: str) -> str:
    """Remove line comments and nested block comments."""
    out = []
    i = depth = 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif depth and two == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "LEAN_COMMENT", "unterminated comment")
    return "".join(out)


def strip_toml_comment(line: str) -> str:
    """Drop a comment, which starts at a hash outside double quotes."""
    quoted = False
    for i, c in enumerate(line):
        if c == '"':
            quoted = not quoted
        elif c == "#" and not quoted:
            return line[:i].strip()
    return line.strip()


def validate_lake_config(raw: Any) -> dict:
    lines = [strip_toml_comment(line) for line in raw.decode("utf-8").split("\n")]
    lines = [line for line in lines if line]
    require(lines.count("autoImplicit = false") == 1, "LEAN_AUTO_IMPLICIT", "autoImplicit must be false")
    require(lines.count('moreLeanArgs = ["-DwarningAsError=true"]') == 3, "LEAN_WARNINGS",
            "warnings must be errors")
    require(lines == list(LAKE_CONFIG), "LEAN_CONFIG", "lakefile.toml differs")
    return {"auto_implicit": False, "warnings_are_errors": True}


def validate_lean_source(name: str, raw: Any, order: list) -> dict:
    """One library file, the umbrella file or Check.lean."""
    code = strip_lean_comments(raw.decode("utf-8"))
    require("\u00ab" not in code and "\u00bb" not in code, "LEAN_QUOTED_NAME", name)
    for word in re.findall(r"[\w.]+", code):
        require(word.split(".")[0] not in LEAN_BANNED, "LEAN_BANNED_TOKEN", name + ": " + word)
    require('"' not in code and "#eval" not in code and "#exit" not in code, "LEAN_BANNED_TOKEN", name)
    lines = [line.strip() for line in code.split("\n") if line.strip()]
    imports = [line for line in lines if line.startswith("import")]
    rest = [line for line in lines if not line.startswith("import")]
    library = ["import TopIdObstructions." + n for n in LEAN_MODULES]
    if name == "Check.lean":
        require(imports == ["import TopIdObstructions"], "LEAN_IMPORT", name)
        require(rest == ["#print axioms " + n for n in order], "LEAN_CHECK_ORDER",
                "Check.lean and the receipt list different theorems or a different order")
    elif name == "TopIdObstructions.lean":
        require(sorted(imports) == library and not rest, "LEAN_IMPORT", name)
    else:
        require(all(line in library for line in imports), "LEAN_IMPORT", name)
    return {"imports": len(imports)}


def validate_audit_imports(raw: Any) -> dict:
    code = strip_lean_comments(raw.decode("utf-8"))
    imports = [line.strip() for line in code.split("\n") if line.strip().startswith("import")]
    require(imports == ["import Lean", "import TopIdObstructions", "import Check"], "LEAN_IMPORT", "KernelAudit.lean")
    return {"imports": 3}


def validate_lean_tree(blobs: dict) -> dict:
    """Pinned digest of all Lean files, so a new SHA256SUMS cannot hide an edit."""
    text = "".join(sha(blobs[n]) + "  " + n + "\n" for n in sorted(blobs))
    require(sha(text.encode("ascii")) == LEAN_TREE_SHA256, "LEAN_TREE_PIN", "a Lean file differs from the pinned bytes")
    return {"sha256": LEAN_TREE_SHA256}


def validate_lean(blobs: dict, order: list) -> dict:
    """The Lean side of the bundle, read as text. The proofs themselves are checked by Lean."""
    require(sorted(blobs) == sorted(LEAN_FILES), "LEAN_FILE_SET", "Lean files differ")
    for name in sorted(blobs):
        require(b"\r" not in blobs[name], "LEAN_CRLF", name)
    for name in LEAN_FILES:
        if name.endswith(".lean") and name != "KernelAudit.lean":
            validate_lean_source(name, blobs[name], order)
    validate_audit_imports(blobs["KernelAudit.lean"])
    out: dict = {"modules": len(LEAN_MODULES), "theorems": len(order)}
    out.update(validate_lake_config(blobs["lakefile.toml"]))
    require(blobs["lean-toolchain"] == b"leanprover/lean4:v4.36.0\n", "LEAN_TOOLCHAIN")
    require(exact_typed_eq(parse_json(blobs["lake-manifest.json"])["packages"], []), "LEAN_PACKAGES")
    out["tree"] = validate_lean_tree(blobs)
    return out


# -------------------------------------------------------------- cube arithmetic


def parity_sign(x: int) -> int:
    return -1 if imod(bin(x).count("1"), 2) else 1


def members(mask: int) -> list:
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def mask_of(points: list) -> int:
    out = 0
    for x in points:
        out |= 1 << x
    return out


def low_monomials(m: int, k: int) -> list:
    out = []
    for size in range(k + 1):
        out += [mask_of(list(c)) for c in itertools.combinations(range(m), size)]
    return sorted(out)


def mobius(values: list) -> list:
    out = list(values)
    step = 1
    while step < len(out):
        for x in range(len(out)):
            if x & step:
                out[x] -= out[x - step]
        step *= 2
    return out


def annihilates(mu: dict, m: int, k: int) -> bool:
    """True if mu is orthogonal to every squarefree monomial of degree at most k."""
    sums = [0] * (1 << m)
    for x, w in mu.items():
        require(0 <= x < (1 << m), "POINT_RANGE")
        sums[x] += w
    for i in range(m):
        step = 1 << i
        for x in range(1 << m):
            if not x & step:
                sums[x] += sums[x + step]
    return all(sums[t] == 0 for t in low_monomials(m, k))


RANK_PRIME = 2147483647


def rank_mod_prime(rows: list) -> int:
    """A lower bound for the rank over the rationals."""
    work = [list(r) for r in rows]
    rank = 0
    width = len(work[0]) if work else 0
    for col in range(width):
        lead = next((i for i in range(rank, len(work)) if imod(work[i][col], RANK_PRIME)), None)
        if lead is None:
            continue
        work[rank], work[lead] = work[lead], work[rank]
        inv, base, exp = 1, imod(work[rank][col], RANK_PRIME), RANK_PRIME - 2
        while exp:
            if imod(exp, 2):
                inv = imod(inv * base, RANK_PRIME)
            base = imod(base * base, RANK_PRIME)
            exp //= 2
        head = [imod(v * inv, RANK_PRIME) for v in work[rank]]
        work[rank] = head
        for i in range(rank + 1, len(work)):
            f = imod(work[i][col], RANK_PRIME)
            if f:
                work[i] = [imod(a - f * b, RANK_PRIME) for a, b in zip(work[i], head)]
        rank += 1
    return rank


def evaluation_rows(points: list, m: int, k: int) -> list:
    mons = low_monomials(m, k)
    return [[1 if x & t == t else 0 for t in mons] for x in points]


def block_halves(m: int, k: int) -> dict:
    """Map positive half to negative half, built from an origin and k+1 column masks."""
    d = k + 1
    out: dict = {}
    seen = set()
    for owner in itertools.product(range(d + 1), repeat=m):
        columns = [0] * d
        for i, c in enumerate(owner):
            if c:
                columns[c - 1] |= 1 << i
        if not all(columns) or tuple(sorted(columns)) in seen:
            continue
        seen.add(tuple(sorted(columns)))
        offsets = [(0, 0)]
        for column in columns:
            offsets += [(x ^ column, p ^ 1) for x, p in offsets]
        for origin in range(1 << m):
            halves = [0, 0]
            for x, p in offsets:
                halves[p] |= 1 << (x ^ origin)
            for a, b in ((halves[0], halves[1]), (halves[1], halves[0])):
                require(out.setdefault(a, b) == b, "BLOCK_HALF_NOT_UNIQUE")
    return out


# --------------------------------------------------------------------- circuits


def circuits_by_flats(m: int, k: int) -> list:
    """Circuits for m = k+2 as complements of maximal flats of the affine cube.

    Every flat carries a basis of the affine forms vanishing on it, stored as
    value vectors. Adding a point eliminates one form. Rank-m flats leave one.
    """
    require(m == k + 2, "CENSUS_SHAPE")
    points = 1 << m
    forms = [tuple([1] * points)] + [tuple(imod(x >> i, 2) for x in range(points)) for i in range(m)]
    level = {0: forms}
    for _ in range(m):
        following: dict = {}
        for flat, basis in level.items():
            covered = flat
            for p in range(points):
                if imod(covered >> p, 2):
                    continue
                lead = next(i for i, v in enumerate(basis) if v[p])
                head = basis[lead]
                reduced = []
                for i, v in enumerate(basis):
                    if i == lead:
                        continue
                    if v[p]:
                        w = [head[p] * a - v[p] * b for a, b in zip(v, head)]
                        g = 0
                        for a in w:
                            g = gcd2(g, a)
                        v = tuple(a // g for a in w) if g > 1 else tuple(w)
                    reduced.append(v)
                closed = 0
                for x in range(points):
                    if not any(v[x] for v in reduced):
                        closed |= 1 << x
                covered |= closed
                if closed not in following:
                    following[closed] = reduced
        level = following
    out = []
    for flat, basis in level.items():
        require(len(basis) == 1, "CENSUS_FLAT_RANK")
        pos = neg = 0
        for x in range(points):
            v = basis[0][x] * parity_sign(x)
            if v > 0:
                pos |= 1 << x
            elif v < 0:
                neg |= 1 << x
        out.append((pos, neg))
        out.append((neg, pos))
    return sorted(out)


def census_summary(m: int, k: int) -> dict:
    circuits = circuits_by_flats(m, k)
    require(len(set(circuits)) == len(circuits), "CENSUS_DUPLICATE")
    hist: dict = {}
    for pos, neg in circuits:
        key = (bin(pos).count("1"), bin(neg).count("1"))
        hist[key] = hist.get(key, 0) + 1
    halves = block_halves(m, k)
    smallest = {p: n for p, n in circuits if bin(p).count("1") == ipow(2, k)}
    require(smallest == halves, "CENSUS_BLOCKS", "minimum positive circuits are not the blocks")
    text = "".join(f"{pos}:{neg}\n" for pos, neg in circuits)
    return {
        "m": m,
        "k": k,
        "oriented": len(circuits),
        "positive_sizes": sorted({p for p, _ in hist}),
        "histogram": [[p, n, hist[(p, n)]] for p, n in sorted(hist)],
        "sha256": sha(text.encode("ascii")),
        "blocks": len(halves),
        "set": frozenset(circuits),
        "rank_checked": _rank_check(circuits, m, k),
    }


def _rank_check(circuits: list, m: int, k: int) -> int:
    """Direct nullity-one rank test: every circuit at (4,2), one per size class otherwise."""
    chosen = circuits
    if m > 4:
        first: dict = {}
        for pos, neg in circuits:
            first.setdefault((bin(pos).count("1"), bin(neg).count("1")), (pos, neg))
        chosen = list(first.values())
    for pos, neg in chosen:
        support = members(pos | neg)
        require(rank_mod_prime(evaluation_rows(support, m, k)) == len(support) - 1, "CENSUS_NOT_CIRCUIT")
    return len(chosen)


def validate_census(obj: Any, computed: list) -> dict:
    need_keys(obj, {"schema", "cases"}, "CENSUS_SCHEMA")
    require(obj["schema"] == "i2.circuit_census.v1", "CENSUS_SCHEMA")
    require(type(obj["cases"]) is list and len(obj["cases"]) == len(computed), "CENSUS_SCHEMA")
    for case, truth in zip(obj["cases"], computed):
        m, k = truth["m"], truth["k"]
        need_keys(
            case, {"m", "k", "oriented_circuits", "positive_sizes", "histogram", "sha256", "representatives"},
            "CENSUS_SCHEMA",
        )
        require(exact_typed_eq([case["m"], case["k"]], [m, k]), "CENSUS_SCHEMA")
        require(exact_typed_eq(case["oriented_circuits"], truth["oriented"]), "CENSUS_COUNT")
        require(exact_typed_eq(case["positive_sizes"], truth["positive_sizes"]), "CENSUS_SIZES")
        require(exact_typed_eq(case["histogram"], truth["histogram"]), "CENSUS_HISTOGRAM")
        require(case["sha256"] == truth["sha256"], "CENSUS_DIGEST")
        reps = case["representatives"]
        require(type(reps) is list, "CENSUS_SCHEMA")
        require(exact_typed_eq([r[:2] for r in reps], [h[:2] for h in truth["histogram"]]), "CENSUS_REPRESENTATIVE")
        for p, n, pos, neg in reps:
            require(int_list(pos) and int_list(neg) and len(pos) == p and len(neg) == n, "CENSUS_REPRESENTATIVE")
            require((mask_of(pos), mask_of(neg)) in truth["set"], "CENSUS_REPRESENTATIVE")
    return {
        "cases": [
            {key: c[key] for key in ("m", "k", "oriented", "positive_sizes", "sha256", "blocks", "rank_checked")}
            for c in computed
        ]
    }


def validate_census_csv(raw: Any, computed: list) -> dict:
    lines = ["m,k,positive,negative,oriented_circuits"]
    for c in computed:
        lines += [f"{c['m']},{c['k']},{p},{n},{count}" for p, n, count in c["histogram"]]
    require(raw == ("\n".join(lines) + "\n").encode("ascii"), "CENSUS_CSV")
    return {"rows": len(lines) - 1}


# ------------------------------------------------------- scores and certificates


def score_map(records: Any) -> dict:
    require(type(records) is list and len(records) > 0, "SCORE_SCHEMA")
    out: dict = {}
    for item in records:
        require(type(item) is list and len(item) == 2 and is_int(item[0]) and int_list(item[1]), "SCORE_SCHEMA")
        require(item[0] not in out, "SCORE_SCHEMA", "label twice")
        out[item[0]] = item[1]
    return out


def score_table(scores: dict, m: int, k: int) -> dict:
    """label -> list of score values on every corner."""
    mons = low_monomials(m, k)
    out = {}
    for label, coeffs in scores.items():
        require(len(coeffs) == len(mons), "SCORE_DEGREE", "coefficient count")
        out[label] = [sum(c for c, t in zip(coeffs, mons) if c and x & t == t) for x in range(1 << m)]
    return out


def errors_of(values: dict, table: dict) -> list:
    """Corners where the observed label is not the strict winner."""
    bad = []
    for x in sorted(table):
        win = table[x]
        require(win in values, "SCORE_LABEL_MISSING")
        best = values[win][x]
        if any(lab != win and row[x] >= best for lab, row in values.items()):
            bad.append(x)
    return bad


def check_scores(table: dict, records: Any, m: int, k: int) -> None:
    scores = score_map(records)
    require(set(scores) == set(table.values()), "SCORE_LABEL_SET")
    require(not errors_of(score_table(scores, m, k), table), "SCORE_NOT_STRICT")


def check_certificate(table: dict, entries: Any, m: int, k: int) -> list:
    """Weights on winner-minus-rival comparisons. Returns the support."""
    require(type(entries) is list and len(entries) > 0, "CERT_EMPTY")
    arrays: dict = {}
    labels = set(table.values())
    for item in entries:
        require(int_list(item) and len(item) == 3, "CERT_SCHEMA")
        x, rival, weight = item
        require(x in table, "CERT_UNOBSERVED")
        require(rival in labels and rival != table[x], "CERT_RIVAL")
        require(weight > 0, "CERT_SIGN")
        for label, value in ((table[x], weight), (rival, -weight)):
            mu = arrays.setdefault(label, {})
            mu[x] = mu.get(x, 0) + value
    total: dict = {}
    for label, mu in arrays.items():
        for x, v in mu.items():
            require(v == 0 or (v > 0) == (table[x] == label), "CERT_SIGN")
            total[x] = total.get(x, 0) + v
        require(annihilates(mu, m, k), "CERT_NOT_ANNIHILATING")
    require(all(v == 0 for v in total.values()), "CERT_NOT_CONSERVED")
    return sorted({item[0] for item in entries})


# ----------------------------------------------------- two labels on the 3-cube


def separable_and_obstructed() -> dict:
    """Decide all 3^8 two-label partial tables on the 3-cube without the producer."""
    thresholds = set()
    for w in itertools.product(range(-2, 3), repeat=3):
        for t in range(-13, 14, 2):
            mask = 0
            for x in range(8):
                if 2 * sum(w[i] for i in range(3) if imod(x >> i, 2)) > t:
                    mask |= 1 << x
            thresholds.add(mask)
    obstructions = set()
    for mu in itertools.product(range(-2, 3), repeat=8):
        if sum(mu) or any(sum(mu[x] for x in range(8) if imod(x >> i, 2)) for i in range(3)):
            continue
        if any(mu):
            obstructions.add((mask_of([x for x in range(8) if mu[x] > 0]), mask_of([x for x in range(8) if mu[x] < 0])))
    feasible = set()
    checked = 0
    for a in range(256):
        rest = 255 ^ a
        b = rest
        while True:
            yes = any(p & a == a and not p & b for p in thresholds)
            no = any(p & a == p and q & b == q for p, q in obstructions)
            require(yes != no, "PAIR_DECISION_INCOMPLETE")
            if yes:
                feasible.add((a, b))
            checked += 1
            if not b:
                break
            b = (b - 1) & rest
    return {"feasible": frozenset(feasible), "checked": checked, "threshold_functions": len(thresholds)}


def pairs_all_separable(table: dict, pairs: dict) -> bool:
    masks: dict = {}
    for x, label in table.items():
        masks[label] = masks.get(label, 0) | (1 << x)
    return all(
        (masks[a], masks[b]) in pairs["feasible"] for a, b in itertools.combinations(sorted(masks), 2)
    )


# ------------------------------------------------------------------- partitions


def set_partitions() -> list:
    out: list = []

    def extend(prefix: str, used: int) -> None:
        if len(prefix) == 8:
            out.append(prefix)
            return
        for c in range(used + 1):
            extend(prefix + str(c), used + 1 if c == used else used)

    extend("", 0)
    return out


def table_of(text: str) -> dict:
    return {x: int(c) for x, c in enumerate(text)}


def check_partition_record(record: Any, text: str) -> bool:
    """Returns True for a feasible table."""
    require(type(record) is dict and set(record) in ({"t", "s"}, {"t", "c"}), "PARTITION_SCHEMA")
    require(record["t"] == text, "PARTITION_ORDER")
    if "s" in record:
        check_scores(table_of(text), record["s"], 3, 1)
        return True
    check_certificate(table_of(text), record["c"], 3, 1)
    return False


def validate_partitions(obj: Any, pairs: dict) -> dict:
    need_keys(obj, {"schema", "total", "infeasible", "pairwise_pass_jointly_fail", "records"}, "PARTITION_SCHEMA")
    require(obj["schema"] == "i2.partitions_3_1.v1", "PARTITION_SCHEMA")
    expected = set_partitions()
    require(type(obj["records"]) is list and len(obj["records"]) == len(expected), "PARTITION_COUNT")
    traps = []
    infeasible = 0
    for record, text in zip(obj["records"], expected):
        if not check_partition_record(record, text):
            infeasible += 1
            if pairs_all_separable(table_of(text), pairs):
                traps.append(text)
    require(exact_typed_eq(obj["total"], len(expected)), "PARTITION_TOTAL")
    require(exact_typed_eq(obj["infeasible"], infeasible), "PARTITION_TOTAL")
    require(exact_typed_eq(obj["pairwise_pass_jointly_fail"], len(traps)), "PARTITION_TOTAL")
    return {
        "total": len(expected),
        "feasible": len(expected) - infeasible,
        "infeasible": infeasible,
        "pairwise_pass_jointly_fail": len(traps),
        "traps": traps,
    }


# ----------------------------------------------------------- packing witnesses


def validate_witness(obj: Any, pairs: dict) -> dict:
    need_keys(
        obj, {"schema", "table", "minimal_obstructions", "maximal_feasible", "repair", "packing", "four_label"},
        "WITNESS_SCHEMA",
    )
    require(obj["schema"] == "i2.witness_3_1.v1" and obj["table"] == "00122101", "WITNESS_SCHEMA")
    table = table_of(obj["table"])
    cores = []
    for item in obj["minimal_obstructions"]:
        need_keys(item, {"points", "c"}, "WITNESS_SCHEMA")
        points = item["points"]
        require(int_list(points), "WITNESS_SCHEMA")
        sub = {x: table[x] for x in points}
        require(check_certificate(sub, item["c"], 3, 1) == points, "WITNESS_SUPPORT")
        cores.append(mask_of(points))
    good = []
    for item in obj["maximal_feasible"]:
        need_keys(item, {"points", "s"}, "WITNESS_SCHEMA")
        require(int_list(item["points"]), "WITNESS_SCHEMA")
        sub = {x: table[x] for x in item["points"]}
        check_scores(sub, item["s"], 3, 1)
        good.append(mask_of(item["points"]))
    for subset in range(256):
        contains = any(subset & c == c for c in cores)
        covered = any(subset & g == subset for g in good)
        require(contains != covered, "WITNESS_INCOMPLETE", "some subset is undecided")
    packing = 0
    for size in range(1, len(cores) + 1):
        for chosen in itertools.combinations(cores, size):
            if all(not a & b for a, b in itertools.combinations(chosen, 2)):
                packing = size
    repair = min(8 - bin(g).count("1") for g in good)
    require(exact_typed_eq(obj["repair"], repair), "WITNESS_REPAIR")
    require(exact_typed_eq(obj["packing"], packing), "WITNESS_PACKING")
    four = obj["four_label"]
    need_keys(four, {"table", "c"}, "WITNESS_SCHEMA")
    require(type(four["table"]) is str and len(four["table"]) == 8, "WITNESS_SCHEMA")
    ft = table_of(four["table"])
    require(len(set(ft.values())) == 4, "WITNESS_FOUR_LABELS")
    check_certificate(ft, four["c"], 3, 1)
    require(pairs_all_separable(ft, pairs), "WITNESS_FOUR_PAIRWISE")
    return {
        "table": obj["table"],
        "minimal_obstructions": len(cores),
        "repair": repair,
        "packing": packing,
        "four_label_table": four["table"],
        "four_label_pairwise_separable": True,
    }


# ------------------------------------------------------------- (5,2) 8 labels


def validate_feasible(obj: Any, halves: dict) -> dict:
    need_keys(obj, {"schema", "table", "scores", "candidate_halves"}, "FEASIBLE_SCHEMA")
    require(obj["schema"] == "i2.feasible_5_2.v1", "FEASIBLE_SCHEMA")
    require(int_list(obj["table"]) and len(obj["table"]) == 32, "FEASIBLE_SCHEMA")
    table = dict(enumerate(obj["table"]))
    require(sorted(set(table.values())) == list(range(8)), "FEASIBLE_LABELS")
    check_scores(table, obj["scores"], 5, 2)
    require(exact_typed_eq([item[0] for item in obj["candidate_halves"]], list(range(8))), "FEASIBLE_HALF")
    for label, points in obj["candidate_halves"]:
        require(int_list(points), "FEASIBLE_HALF")
        require(mask_of(points) in halves and all(table[x] == label for x in points), "FEASIBLE_HALF")
    h = exchange_components(table, halves, 5, 2)
    require(len(h["cores"]) == 0, "FEASIBLE_EXCHANGE")
    return {"labels": 8, "observed": 32, "strict_scores": True, "labels_with_ray": h["rays"], "h": 0}


# -------------------------------------------------- exchange graph (Theorem 3)


def conservation_weights(vectors: list, points: list) -> list | None:
    """Positive weights with zero sum, if the solution space is a positive ray."""
    rows = [[v.get(x, 0) for v in vectors] for x in points]
    n = len(vectors)
    pivots: list = []
    rank = 0
    for col in range(n):
        lead = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if lead is None:
            continue
        rows[rank], rows[lead] = rows[lead], rows[rank]
        head = rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                rows[i] = [head[col] * a - rows[i][col] * b for a, b in zip(rows[i], head)]
                g = 0
                for a in rows[i]:
                    g = gcd2(g, a)
                if g > 1:
                    rows[i] = [a // g for a in rows[i]]
        pivots.append(col)
        rank += 1
    free = [c for c in range(n) if c not in pivots]
    if len(free) != 1:
        return None
    solution = [Fraction(0)] * n
    solution[free[0]] = Fraction(1)
    for i, col in enumerate(pivots):
        solution[col] = Fraction(-rows[i][free[0]], rows[i][col])
    return solution if all(v > 0 for v in solution) else None


def exchange_components(table: dict, halves: dict, m: int, k: int) -> dict:
    wins: dict = {}
    for x, label in table.items():
        wins[label] = wins.get(label, 0) | (1 << x)
    cap = 5 * ipow(2, k - 2)
    ray = {}
    for label, mask in wins.items():
        require(bin(mask).count("1") < cap, "EXCHANGE_CAP")
        found = [(p, n) for p, n in halves.items() if p & mask == p and not n & mask]
        require(len(found) <= 1, "EXCHANGE_NOT_UNIQUE")
        if found:
            ray[label] = found[0]
    reach = {}
    for label in ray:
        seen = {label}
        stack = [label]
        while stack:
            a = stack[-1]
            stack = stack[:-1]
            for b in ray:
                if b not in seen and ray[a][1] & ray[b][0]:
                    seen.add(b)
                    stack.append(b)
        reach[label] = frozenset(seen)
    cores = []
    for comp in sorted({frozenset(r) for r in reach.values()}, key=sorted):
        if not all(reach[j] == comp for j in comp):
            continue
        union = 0
        for j in comp:
            union |= ray[j][0]
        if any(ray[j][1] & ~union for j in comp):
            continue
        order = sorted(comp)
        vectors = []
        for j in order:
            v = {x: 1 for x in members(ray[j][0])}
            v.update({x: -1 for x in members(ray[j][1])})
            vectors.append(v)
        support = sorted({x for v in vectors for x in v})
        if conservation_weights(vectors, support) is not None:
            cores.append(members(union))
    return {"cores": sorted(cores), "rays": len(ray)}


REPAIR_NAMES = (
    "h0_gray_minus_corner", "h1_gray_eight", "h1_inactive_feeder", "h2_two_gray_fours",
    "h3_three_squares", "h4_four_squares",
)


def check_repair_case(case: Any, halves: dict) -> dict:
    need_keys(
        case,
        {"name", "m", "k", "table", "obstructions", "h", "hamming_deleted", "hamming_scores", "costs",
         "weighted_deleted", "weighted_scores", "weighted_cost"},
        "REPAIR_SCHEMA",
    )
    require(exact_typed_eq([case["m"], case["k"]], [5, 2]), "REPAIR_SCHEMA")
    table = {}
    for item in case["table"]:
        require(int_list(item) and len(item) == 2 and item[0] not in table and 0 <= item[0] < 32, "REPAIR_TABLE")
        table[item[0]] = item[1]
    costs = {}
    for item in case["costs"]:
        require(int_list(item) and len(item) == 2 and item[0] not in costs and item[1] >= 0, "REPAIR_COSTS")
        costs[item[0]] = item[1]
    require(set(costs) == set(table), "REPAIR_COSTS")
    supports = [check_certificate(table, entries, 5, 2) for entries in case["obstructions"]]
    flat = [x for s in supports for x in s]
    require(len(flat) == len(set(flat)), "REPAIR_NOT_DISJOINT")
    h = len(supports)
    require(exact_typed_eq(case["h"], h), "REPAIR_H")

    def restored(deleted: list, records: Any) -> int:
        require(int_list(deleted) and len(deleted) == h, "REPAIR_DELETIONS")
        require(all(x in s for x, s in zip(deleted, supports)), "REPAIR_DELETIONS")
        rest = {x: v for x, v in table.items() if x not in deleted}
        scores = score_map(records)
        require(set(scores) == set(rest.values()), "SCORE_LABEL_SET")
        values = score_table(scores, 5, 2)
        require(not errors_of(values, rest), "SCORE_NOT_STRICT")
        relabelled = dict(table)
        for x in deleted:
            relabelled[x] = max(sorted(values), key=lambda lab: values[lab][x])
        changed = sum(1 for x in table if relabelled[x] != table[x])
        for x, lab in relabelled.items():
            require(all(values[lab][x] >= row[x] for row in values.values()), "REPAIR_RELABEL")
        return changed

    changes = restored(case["hamming_deleted"], case["hamming_scores"])
    require(changes <= h, "REPAIR_HAMMING")
    restored(case["weighted_deleted"], case["weighted_scores"])
    optimum = sum(min(costs[x] for x in s) for s in supports)
    require(sum(costs[x] for x in case["weighted_deleted"]) == optimum, "REPAIR_WEIGHTED_NOT_OPTIMAL")
    require(exact_typed_eq(case["weighted_cost"], optimum), "REPAIR_WEIGHTED_COST")
    graph = exchange_components(table, halves, 5, 2)
    require(graph["cores"] == sorted(supports), "REPAIR_EXCHANGE_MISMATCH")
    return {"name": case["name"], "h": h, "minimum_changes": h, "maximum_disjoint": h, "weighted_cost": optimum,
            "labels_with_ray": graph["rays"]}


def validate_repairs(obj: Any, halves: dict) -> dict:
    need_keys(obj, {"schema", "cases"}, "REPAIR_SCHEMA")
    require(obj["schema"] == "i2.repair_tables.v1", "REPAIR_SCHEMA")
    require(type(obj["cases"]) is list and [c.get("name") for c in obj["cases"]] == list(REPAIR_NAMES),
            "REPAIR_CASE_SET")
    rows = [check_repair_case(case, halves) for case in obj["cases"]]
    require(sorted({r["h"] for r in rows}) == [0, 1, 2, 3, 4], "REPAIR_H_RANGE")
    return {"cases": rows}


# ------------------------------------------------------------------ Gray cycles


def gray_cycle(r: int) -> list:
    out = [0]
    for i in range(r):
        out = out + [v + ipow(2, i) for v in reversed(out)]
    return out


def carry_faces(m: int, k: int, cycle: list, hole: int) -> list:
    block = ipow(2, k)
    carry = 0
    out = []
    for j, v in enumerate(cycle):
        following = cycle[imod(j + 1, len(cycle))]
        fibre = [1] * block
        if hole // block == v:
            fibre[imod(hole, block)] = 1 - ipow(2, m)
        fibre[0] += carry
        carry = sum(fibre)
        orientation = -1 if imod(j, 2) else 1
        out.append([
            [parity_sign(t + block * v) * orientation * fibre[t] for t in range(block)],
            [parity_sign(t + block * following) * orientation * (-carry if t == 0 else 0) for t in range(block)],
        ])
    require(carry == 0, "GRAY_CARRY")
    return out


def check_gray_hole(m: int, k: int, cycle: list, winners: list, faces: Any, hole: int, penalty: int) -> None:
    """Degree at most k on every face and a strict winner at every retained corner."""
    block = ipow(2, k)
    size = ipow(2, m)
    n = len(cycle)
    require(type(faces) is list and len(faces) == n, "GRAY_SCHEMA")
    seen: list = [{} for _ in range(size)]
    for j, (start, end) in enumerate(faces):
        require(int_list(start) and int_list(end) and len(start) == block and len(end) == block, "GRAY_SCHEMA")
        require(mobius(start + end)[-1] == 0, "GRAY_DEGREE")
        require(all(2 * abs(v) < penalty for v in start + end), "GRAY_PENALTY")
        for v, values in ((cycle[j], start), (cycle[imod(j + 1, n)], end)):
            for t in range(block):
                seen[t + block * v][j] = values[t]
    for x in range(size):
        require(len(seen[x]) == 2 and winners[x] in seen[x], "GRAY_INCIDENCE")
        other = next(j for j in seen[x] if j != winners[x])
        margin = seen[x][winners[x]] - seen[x][other]
        if x == hole:
            require(margin <= 0, "GRAY_HOLE_NOT_PLANTED")
        else:
            require(margin > 0, "GRAY_NOT_STRICT")


def check_gray_full(m: int, k: int, cycle: list, winners: list, faces: list, hole: int, penalty: int) -> None:
    """Expand every label to all corners and test degree and winners literally."""
    block = ipow(2, k)
    size = ipow(2, m)
    r = m - k
    n = len(cycle)
    values = {}
    for j, (start, end) in enumerate(faces):
        a, b = cycle[j], cycle[imod(j + 1, n)]
        edge = a ^ b
        fixed = (ipow(2, r) - 1) ^ edge
        row = []
        for x in range(size):
            t, v = imod(x, block), x // block
            face = start if v & edge == a & edge else end
            row.append(face[t] - penalty * bin((v ^ a) & fixed).count("1"))
        coeffs = mobius(row)
        require(all(c == 0 for t, c in enumerate(coeffs) if bin(t).count("1") > k), "GRAY_DEGREE")
        values[j] = row
    table = {x: winners[x] for x in range(size) if x != hole}
    require(not errors_of(values, table), "GRAY_NOT_STRICT")


def faces_digest(faces: list) -> str:
    text = "".join(json.dumps([hole, item], separators=(",", ":")) + "\n" for hole, item in enumerate(faces))
    return sha(text.encode("ascii"))


def check_gray_case(case: Any, m: int, k: int) -> dict:
    keys = {"m", "k", "cycle", "winners", "labels", "deletions", "penalty", "faces_sha256"}
    if m <= 5:
        keys = keys | {"faces"}
    need_keys(case, keys, "GRAY_SCHEMA")
    r = m - k
    n = ipow(2, r)
    size = ipow(2, m)
    block = ipow(2, k)
    require(exact_typed_eq([case["m"], case["k"], case["labels"], case["deletions"]], [m, k, n, size]),
            "GRAY_SCHEMA")
    cycle = case["cycle"]
    require(exact_typed_eq(cycle, gray_cycle(r)), "GRAY_CYCLE")
    for j in range(n):
        require(bin(cycle[j] ^ cycle[imod(j + 1, n)]).count("1") == 1, "GRAY_CYCLE")
    winners = case["winners"]
    require(int_list(winners) and len(winners) == size, "GRAY_SCHEMA")
    arrays: list = [{} for _ in range(n)]
    for j in range(n):
        for v in (cycle[j], cycle[imod(j + 1, n)]):
            for t in range(block):
                x = t + block * v
                arrays[j][x] = arrays[j].get(x, 0) + parity_sign(x) * (-1 if imod(j, 2) else 1)
    totals = [0] * size
    for j, mu in enumerate(arrays):
        require(annihilates(mu, m, k), "GRAY_CERTIFICATE")
        for x, w in mu.items():
            require(w == 0 or (w > 0) == (winners[x] == j), "GRAY_WINNERS")
            totals[x] += w
    require(all(v == 0 for v in totals), "GRAY_CERTIFICATE")
    require(sorted(set(winners)) == list(range(n)), "GRAY_LABEL_COUNT")
    penalty = case["penalty"]
    require(is_int(penalty) and penalty > 0, "GRAY_SCHEMA")
    rebuilt = [carry_faces(m, k, cycle, hole) for hole in range(size)]
    for hole in range(size):
        check_gray_hole(m, k, cycle, winners, rebuilt[hole], hole, penalty)
    if m <= 5:
        # The digest is taken over the faces in the file, and those must be the recomputed ones.
        stored = case["faces"]
        require(type(stored) is list and len(stored) == size, "GRAY_SCHEMA")
        for hole in range(size):
            check_gray_hole(m, k, cycle, winners, stored[hole], hole, penalty)
            check_gray_full(m, k, cycle, winners, stored[hole], hole, penalty)
        require(case["faces_sha256"] == faces_digest(stored), "GRAY_DIGEST", "digest of the stored faces")
        require(exact_typed_eq(stored, rebuilt), "GRAY_STORED_FACES", "stored faces differ from the recomputed ones")
    require(case["faces_sha256"] == faces_digest(rebuilt), "GRAY_DIGEST", "digest of the recomputed faces")
    return {"m": m, "k": k, "labels": n, "deletions": size}


def validate_gray(obj: Any) -> dict:
    need_keys(obj, {"schema", "cases", "total_deletions"}, "GRAY_SCHEMA")
    require(obj["schema"] == "i2.gray_cycles.v1", "GRAY_SCHEMA")
    shapes = [(m, k) for m in range(2, 9) for k in range(1, m)]
    require(type(obj["cases"]) is list and len(obj["cases"]) == len(shapes), "GRAY_CASE_COUNT")
    rows = [check_gray_case(case, m, k) for case, (m, k) in zip(obj["cases"], shapes)]
    total = sum(r["deletions"] for r in rows)
    require(exact_typed_eq(obj["total_deletions"], total), "GRAY_TOTAL")
    return {"cases": len(rows), "max_m": 8, "corner_deletions": total}


# --------------------------------------------------------------- lifted squares

PLUS_WINS = (0, 8, 13, 14)
MINUS_WINS = (1, 4, 10, 12)


def lifted_table(k: int) -> dict:
    table = {}
    for x in range(ipow(2, k + 3)):
        base, z = imod(x, 16), x // 16
        if base in PLUS_WINS:
            table[x] = 0 if parity_sign(z) > 0 else 1
        elif base in MINUS_WINS:
            table[x] = 1 if parity_sign(z) > 0 else 0
    return table


def closed_form_score(k: int) -> list:
    out = []
    for x in range(ipow(2, k + 3)):
        a, b, c, z = imod(x, 2), imod(x // 2, 2), imod(x // 4, 2), x // 16
        linear = -3 + 2 * a + 2 * b + 2 * c
        quadratic = 1 - a - b - c + a * c + b * c
        origin = ipow(2, k - 1) if z == 0 else 0
        out.append(parity_sign(z) * linear + 4 * quadratic * (parity_sign(z) - origin))
    return out


def polynomial_values(terms: Any, m: int, k: int) -> list:
    require(type(terms) is list, "LIFT_SCHEMA")
    values = [0] * ipow(2, m)
    for term in terms:
        require(int_list(term) and len(term) == 2, "LIFT_SCHEMA")
        mono, coeff = term
        require(0 <= mono < len(values) and bin(mono).count("1") <= k, "LIFT_DEGREE")
        for x in range(len(values)):
            if x & mono == mono:
                values[x] += coeff
    return values


def check_lifted_case(case: Any, k: int) -> dict:
    need_keys(
        case,
        {"k", "m", "observed", "wins_per_label", "polynomial", "errors", "squares", "private_points",
         "rank", "nullity", "repair", "packing"},
        "LIFT_SCHEMA",
    )
    m = k + 3
    table = lifted_table(k)
    points = sorted(table)
    require(exact_typed_eq([case["k"], case["m"], case["observed"]], [k, m, len(points)]), "LIFT_SCHEMA")
    wins = [sum(1 for v in table.values() if v == lab) for lab in (0, 1)]
    require(wins == [ipow(2, k + 1)] * 2 and exact_typed_eq(case["wins_per_label"], wins[0]), "LIFT_WINS")
    values = polynomial_values(case["polynomial"], m, k)
    require(values == closed_form_score(k), "LIFT_FORMULA")
    errors = errors_of({0: values, 1: [0] * len(values)}, table)
    require(errors == [0, 8] and exact_typed_eq(case["errors"], errors), "LIFT_ERRORS")
    squares = []
    require(type(case["squares"]) is list and len(case["squares"]) == 3, "LIFT_SCHEMA")
    for square in case["squares"]:
        mu = {}
        for item in square:
            require(int_list(item) and len(item) == 2 and item[0] not in mu, "LIFT_SCHEMA")
            mu[item[0]] = item[1]
        require(all(x in table and w != 0 and (w > 0) == (table[x] == 0) for x, w in mu.items()), "LIFT_SIGNS")
        require(annihilates(mu, m, k), "LIFT_ANNIHILATE")
        squares.append(mu)
    supports = [set(s) for s in squares]
    require(all(a & b for a, b in itertools.combinations(supports, 2)), "LIFT_PAIRWISE")
    require(not supports[0] & supports[1] & supports[2], "LIFT_TRIPLE")
    private = []
    for i, support in enumerate(supports):
        own = support - {x for j, t in enumerate(supports) if j != i for x in t}
        require(len(own) > 0, "LIFT_PRIVATE")
        private.append(min(own))
    require(exact_typed_eq(case["private_points"], private), "LIFT_PRIVATE")
    rank = rank_mod_prime(evaluation_rows(points, m, k))
    # Three independent annihilators give nullity >= 3; the modular rank gives nullity <= 3.
    require(len(points) - rank == 3, "LIFT_NULLITY")
    require(exact_typed_eq([case["rank"], case["nullity"]], [rank, 3]), "LIFT_RANK")
    for x in points:
        require(any(x not in s for s in supports), "LIFT_ONE_REPAIR")
    packing = max(
        size for size in (1, 2, 3)
        if any(all(not a & b for a, b in itertools.combinations(c, 2)) for c in itertools.combinations(supports, size))
    )
    require(exact_typed_eq([case["repair"], case["packing"]], [len(errors), packing]), "LIFT_REPAIR_PACKING")
    return {"k": k, "observed": len(points), "rank": rank, "nullity": 3, "repair": len(errors), "packing": packing}


def validate_lifted(obj: Any) -> dict:
    need_keys(obj, {"schema", "cases"}, "LIFT_SCHEMA")
    require(obj["schema"] == "i2.lifted_squares.v1", "LIFT_SCHEMA")
    require(type(obj["cases"]) is list and len(obj["cases"]) == 6, "LIFT_CASE_COUNT")
    return {"cases": [check_lifted_case(c, k) for k, c in enumerate(obj["cases"], 1)]}


# ------------------------------------------------------------------------- rays


def dense_array(items: Any) -> dict:
    mu = {}
    for item in items:
        require(int_list(item) and len(item) == 2 and item[0] not in mu and item[1] != 0, "RAY_SCHEMA")
        mu[item[0]] = item[1]
    return mu


def signs_split(mu: dict) -> tuple:
    return (sorted(x for x, v in mu.items() if v > 0), sorted(x for x, v in mu.items() if v < 0))


def parity_affine(m: int, active: int, shift: int) -> dict:
    out = {}
    for x in range(ipow(2, m)):
        v = parity_sign(x) * (bin(imod(x, ipow(2, active))).count("1") - shift)
        if v:
            out[x] = v
    return out


def is_circuit(mu: dict, m: int, k: int) -> bool:
    support = sorted(mu)
    return annihilates(mu, m, k) and rank_mod_prime(evaluation_rows(support, m, k)) == len(support) - 1


def validate_rays(obj: Any) -> dict:
    need_keys(obj, {"schema", "shared_positive", "k1_uniqueness_break", "families"}, "RAY_SCHEMA")
    require(obj["schema"] == "i2.rays.v1", "RAY_SCHEMA")
    shared = []
    require([s.get("k") for s in obj["shared_positive"]] == [2, 3, 4], "RAY_SCHEMA")
    for entry, wanted in zip(obj["shared_positive"], (5, 10, 22)):
        k = entry["k"]
        m = k + 2
        need_keys(entry, {"k", "m", "shared_positive", "shared_count", "rays"}, "RAY_SCHEMA")
        require(exact_typed_eq([entry["m"], len(entry["rays"])], [m, 2]), "RAY_SCHEMA")
        splits = []
        for ray, shift in zip(entry["rays"], (2, 3)):
            need_keys(ray, {"shift", "mu", "counts", "rank"}, "RAY_SCHEMA")
            mu = dense_array(ray["mu"])
            require(mu == parity_affine(m, m, shift) and exact_typed_eq(ray["shift"], shift), "RAY_FORMULA")
            require(is_circuit(mu, m, k), "RAY_NOT_CIRCUIT")
            pos, neg = signs_split(mu)
            require(exact_typed_eq(ray["counts"], [len(pos), len(neg)]), "RAY_COUNTS")
            require(exact_typed_eq(ray["rank"], len(mu) - 1), "RAY_RANK")
            splits.append((pos, neg))
        require(splits[0][0] == splits[1][0] and exact_typed_eq(entry["shared_positive"], splits[0][0]), "RAY_SHARED")
        require(splits[0][1] != splits[1][1], "RAY_SAME_NEGATIVE")
        require(exact_typed_eq(entry["shared_count"], len(splits[0][0])), "RAY_SHARED")
        require(len(splits[0][0]) == wanted, "RAY_SHARED_SIZE")
        shared.append({"k": k, "shared_positive": len(splits[0][0]), "negative_counts": [len(s[1]) for s in splits]})
    breaks = []
    require(len(obj["k1_uniqueness_break"]) == 2, "RAY_SCHEMA")
    for items in obj["k1_uniqueness_break"]:
        mu = dense_array(items)
        require(annihilates(mu, 3, 1), "K1_ANNIHILATE")
        breaks.append(signs_split(mu))
    require(breaks[0][0] == breaks[1][0] == [0, 7] and breaks[0][1] != breaks[1][1], "K1_NOT_A_BREAK")
    families = []
    for k in range(2, 6):
        for active, shift in ((3, 1), (4, 2), (5, 2)):
            if active > k + 2 or (active == 5 and k < 3):
                continue
            mu = parity_affine(k + 2, active, shift)
            require(is_circuit(mu, k + 2, k), "FAMILY_NOT_CIRCUIT")
            pos, neg = signs_split(mu)
            families.append({"k": k, "active": active, "shift": shift, "counts": [len(pos), len(neg)],
                             "rank": len(mu) - 1, "support": len(mu)})
    require(exact_typed_eq(obj["families"], families), "FAMILY_MISMATCH")
    for f in families:
        unit = ipow(2, f["k"])
        if f["active"] <= 4:
            require(f["counts"] == [5 * unit // 4] * 2, "FAMILY_SIZE")
        elif f["k"] >= 4:
            require(f["counts"] == [11 * unit // 8] * 2, "FAMILY_SIZE")
    return {"shared_positive": shared, "k1_shared_positive": breaks[0][0], "family_circuits": len(families)}


# --------------------------------------------------------------------- spectrum

SPECTRUM_INPUTS = (
    ((2, 2, 2, 2, 3, 3, 3), 8, -1, 45),
    ((0, 1, 1, 1, 1, 1, 1, 1), 3, 1, 93),
    ((0, 0, 1, 1, 1, 1, 1, 1, 1), 3, 1, 186),
)


def box_sizes() -> list:
    """Positive sizes below 22 for parity times affine on 6 bits, weights 0..6."""
    signs = [parity_sign(x) for x in range(64)]
    sizes = set()
    for weights in itertools.combinations_with_replacement(range(7), 6):
        sums = [0]
        for w in weights:
            sums += [v + w for v in sums]
        even: dict = {}
        odd: dict = {}
        for x in range(64):
            side = even if signs[x] > 0 else odd
            side[sums[x]] = side.get(sums[x], 0) + 1
        total = sum(weights)
        even_above = sum(even.values()) - even.get(0, 0)
        odd_above = sum(odd.values()) - odd.get(0, 0)
        even_below = odd_below = 0
        for t in range(total + 1):
            for p in (even_above + odd_below, odd_above + even_below):
                if 0 < p < 22:
                    sizes.add(p)
            even_below += even.get(t, 0)
            odd_below += odd.get(t, 0)
            even_above -= even.get(t + 1, 0)
            odd_above -= odd.get(t + 1, 0)
    return sorted(sizes)


def validate_spectrum(obj: Any, box: list) -> dict:
    need_keys(obj, {"schema", "falsified", "box_k4"}, "SPECTRUM_SCHEMA")
    require(obj["schema"] == "i2.spectrum.v1", "SPECTRUM_SCHEMA")
    require(type(obj["falsified"]) is list and len(obj["falsified"]) == 3, "SPECTRUM_SCHEMA")
    rows = []
    for item, (weights, shift, orientation, wanted) in zip(obj["falsified"], SPECTRUM_INPUTS):
        need_keys(item, {"weights", "shift", "orientation", "k", "positive", "negative", "guessed_list"},
                  "SPECTRUM_SCHEMA")
        require(exact_typed_eq([item["weights"], item["shift"], item["orientation"]],
                               [list(weights), shift, orientation]), "SPECTRUM_INPUT")
        m = len(weights)
        k = m - 2
        mu = {}
        for x in range(ipow(2, m)):
            v = orientation * parity_sign(x) * (sum(w for i, w in enumerate(weights) if imod(x >> i, 2)) - shift)
            if v:
                mu[x] = v
        require(annihilates(mu, m, k), "SPECTRUM_ANNIHILATE")
        pos, neg = signs_split(mu)
        listed = sorted({ipow(2, k)} | {3 * ipow(2, k - 1) - ipow(2, i) for i in range(k)})
        require(exact_typed_eq([item["k"], item["positive"], item["negative"]], [k, len(pos), len(neg)]),
                "SPECTRUM_COUNT")
        require(exact_typed_eq(item["guessed_list"], listed), "SPECTRUM_LIST")
        require(len(pos) == wanted and wanted not in listed and wanted < 3 * ipow(2, k - 1),
                "SPECTRUM_NOT_FALSIFYING")
        rows.append({"k": k, "positive": len(pos), "negative": len(neg)})
    expected = {"max_weight": 6, "bits": 6, "positive_sizes_below_22": box}
    require(exact_typed_eq(obj["box_k4"], expected), "SPECTRUM_BOX")
    return {"falsified": rows, "box_k4_positive_sizes_below_22": box}


# ----------------------------------------------------------------------- facial


def validate_facial(obj: Any, halves: dict) -> dict:
    need_keys(obj, {"schema", "tests", "faces", "non_faces", "records"}, "FACIAL_SCHEMA")
    require(obj["schema"] == "i2.facial_4_2.v1", "FACIAL_SCHEMA")
    subsets = list(itertools.combinations(range(16), 4))
    require(type(obj["records"]) is list and len(obj["records"]) == len(subsets), "FACIAL_COUNT")
    mons = low_monomials(4, 2)
    faces = 0
    for record, chosen in zip(obj["records"], subsets):
        require(type(record) is dict and set(record) in ({"y", "f"}, {"y", "n"}), "FACIAL_SCHEMA")
        require(exact_typed_eq(record["y"], list(chosen)), "FACIAL_ORDER")
        is_half = mask_of(list(chosen)) in halves
        if "f" in record:
            f = record["f"]
            require(int_list(f) and len(f) == len(mons), "FACIAL_DEGREE")
            for x in range(16):
                value = sum(c for c, t in zip(f, mons) if x & t == t)
                require(value == 0 if x in chosen else value > 0, "FACIAL_FUNCTIONAL")
            require(not is_half, "FACIAL_CLASSIFICATION")
            faces += 1
        else:
            negative = record["n"]
            require(int_list(negative) and len(negative) == 4 and not set(negative) & set(chosen), "FACIAL_WITNESS")
            mu = {x: 1 for x in chosen}
            mu.update({x: -1 for x in negative})
            require(annihilates(mu, 4, 2), "FACIAL_WITNESS")
            require(is_half, "FACIAL_CLASSIFICATION")
    require(exact_typed_eq([obj["tests"], obj["faces"], obj["non_faces"]],
                           [len(subsets), faces, len(subsets) - faces]), "FACIAL_TOTAL")
    require(len(subsets) - faces == sum(1 for p in halves if bin(p).count("1") == 4), "FACIAL_CLASSIFICATION")
    return {"tests": len(subsets), "faces": faces, "non_faces": len(subsets) - faces}


# ---------------------------------------------------------- provenance receipts

PROVENANCE_SHA256 = "b4ffd1085368c5d07a6f63f446847afa7313d72bca436e768a598fd1b2681a8a"
ROUTER_SHA256 = "094639cb234043560cd1c9fdbd75e734ab3ac30f511985f837e8e26954151b19"


def validate_provenance(obj: Any) -> dict:
    need_keys(obj, {"problem_sha256", "rounds", "dry_run", "models", "cli_versions", "speed", "steps",
                    "tandem_participants", "clean_room_verifier_required"}, "PROVENANCE_SCHEMA")
    require(obj["problem_sha256"] == "93ab50e475e341dc0a2ff2bc8e73fecd5cee9ddc945b81573e350c44b220f9ba",
            "PROVENANCE_PROBLEM")
    require(exact_typed_eq(obj["rounds"], 2) and obj["dry_run"] is False, "PROVENANCE_ROUNDS")
    require(exact_typed_eq(obj["models"], {"opus": "claude-opus-5-6", "astra": "gpt-6.3-astra"}),
            "PROVENANCE_MODELS")
    need_keys(obj["cli_versions"], {"claude", "codex"}, "PROVENANCE_SCHEMA")
    require(all(type(v) is str for v in obj["cli_versions"].values()), "PROVENANCE_SCHEMA")
    require(obj["speed"] == "normal (no fast/ultrafast/service_tier flags)", "PROVENANCE_SPEED")
    require(type(obj["steps"]) is list and len(obj["steps"]) == 4, "PROVENANCE_STEPS")
    for i, step in enumerate(obj["steps"]):
        need_keys(step, {"round", "half", "model", "exit_code", "task_sha256", "fail_closed_handoff"},
                  "PROVENANCE_STEPS")
        half = ("opus", "astra")[imod(i, 2)]
        require(exact_typed_eq([step["round"], step["half"], step["exit_code"], step["fail_closed_handoff"]],
                               [i // 2 + 1, half, 0, False]), "PROVENANCE_STEPS")
        require(step["model"] == obj["models"][half], "PROVENANCE_STEPS")
        require(type(step["task_sha256"]) is str and re.fullmatch("[0-9a-f]{64}", step["task_sha256"]) is not None,
                "PROVENANCE_DIGEST")
    require(exact_typed_eq(obj["tandem_participants"], ["claude-opus-5-6", "gpt-6.3-astra"]),
            "PROVENANCE_PARTICIPANTS")
    require(obj["clean_room_verifier_required"] == "gpt-6.2-sol (plus independent leanchecker/nanoda)",
            "PROVENANCE_CLEAN_ROOM")
    return {"rounds": 2, "steps": 4, "participants": obj["tandem_participants"]}


def validate_router(obj: Any) -> dict:
    """Five public fields and nothing else."""
    need_keys(obj, {"model_family", "route", "task_modified", "task_sha256", "timestamp"}, "ROUTER_SCHEMA")
    require(obj["task_modified"] is False, "ROUTER_TASK_MODIFIED")
    require(obj["route"] == "ROUTE_AMBER_FAIL_CLOSED", "ROUTER_ROUTE")
    require(obj["model_family"] == "claude-opus-5-6", "ROUTER_MODEL")
    require(obj["timestamp"] == "2026-12-27T09:44:38Z", "ROUTER_TIMESTAMP")
    require(obj["task_sha256"] == "5ff3ef741e3822d201544493d403686074d4d269fc4b96001bdf57a8136da744",
            "ROUTER_TASK_DIGEST")
    return dict(obj)


def validate_bytes_pin(raw: Any, expected: str) -> dict:
    require(sha(raw) == expected, "COPY_DIGEST", "copied file differs")
    return {"sha256": expected}


def validate_provenance_copy(raw: Any) -> dict:
    """The source file has no final newline. The copy is the source plus one LF."""
    require(raw.endswith(b"}\n"), "COPY_DIGEST", "expected one added newline")
    return validate_bytes_pin(raw[:-1], PROVENANCE_SHA256)


# ------------------------------------------------- decoys, equivariance, frames


def decoy_pairwise(table: dict, pairs: dict) -> bool:
    """Shortcut: explainable if every pair of labels separates."""
    return pairs_all_separable(table, pairs)


def decoy_local_half(table: dict, halves: dict) -> bool:
    """Shortcut: explainable unless every label holds a candidate parity half."""
    wins: dict = {}
    for x, label in table.items():
        wins[label] = wins.get(label, 0) | (1 << x)
    return not all(any(p & mask == p for p in halves) for mask in wins.values())


def decoy_repair_is_packing(supports: list) -> int:
    """Shortcut: the repair cost is the number of disjoint obstructions."""
    return max(
        size for size in range(1, len(supports) + 1)
        if any(all(not a & b for a, b in itertools.combinations(c, 2)) for c in itertools.combinations(supports, size))
    )


def minimum_hitting(supports: list) -> int:
    points = sorted({x for s in supports for x in s})
    return next(
        size for size in range(1, len(supports) + 1)
        if any(all(set(deleted) & s for s in supports) for deleted in itertools.combinations(points, size))
    )


DECOY_NAMES = ("pairwise_only", "local_parity_half", "repair_equals_packing")


def run_decoys(ctx: dict, partition_report: dict) -> dict:
    """Each frame: (truth proven by an exact witness, the shortcut's answer)."""
    frames: dict = {name: [] for name in DECOY_NAMES}
    records = {r["t"]: r for r in ctx["json"]["i2_partitions_3_1.json"]["records"]}
    for text in partition_report["traps"]:
        truth = check_partition_record(records[text], text)
        frames["pairwise_only"].append((truth, decoy_pairwise(table_of(text), ctx["pairs"])))
    eight = dict(enumerate(ctx["json"]["i2_feasible_5_2.json"]["table"]))
    check_scores(eight, ctx["json"]["i2_feasible_5_2.json"]["scores"], 5, 2)
    frames["local_parity_half"].append((True, decoy_local_half(eight, ctx["halves52"])))
    for case in ctx["json"]["i2_lifted_squares.json"]["cases"]:
        supports = [{x for x, _ in square} for square in case["squares"]]
        frames["repair_equals_packing"].append((minimum_hitting(supports), decoy_repair_is_packing(supports)))
    out = {}
    for name in DECOY_NAMES:
        rows = frames[name]
        out[name] = {"frames": len(rows), "correct": sum(1 for t, a in rows if exact_typed_eq(t, a))}
    return out


def validate_decoys(report: dict) -> dict:
    require(sorted(report) == sorted(DECOY_NAMES), "DECOY_SET")
    for name, row in report.items():
        require(row["frames"] > 0 and row["correct"] == 0, "DECOY_NOT_DEFEATED", name)
    return report


def permute_point(x: int, order: tuple) -> int:
    out = 0
    for i, j in enumerate(order):
        out |= imod(x >> i, 2) << j
    return out + ((x >> len(order)) << len(order))


def terms_above(rows: Any, k: int) -> int:
    """Nonzero Moebius coefficients of degree above k, over all the given score functions."""
    return sum(1 for row in rows for t, c in enumerate(mobius(row)) if c != 0 and bin(t).count("1") > k)


def arm_result(base: int, passed: int, functions: int, above: int) -> dict:
    return {"base": base, "passed": passed, "functions": functions, "above": above}


def arm_point_map(move: Any, ctx: dict) -> dict:
    """Lifted tables: move table and scores together; the error set must move too."""
    base = passed = above = 0
    for k in range(1, 7):
        table = lifted_table(k)
        values = closed_form_score(k)
        size = len(values)
        image = [move(x) for x in range(size)]
        require(sorted(image) == list(range(size)), "EQUIV_NOT_BIJECTIVE")
        new_values = [0] * size
        for x in range(size):
            new_values[image[x]] = values[x]
        new_table = {image[x]: v for x, v in table.items()}
        zero = [0] * size
        old_errors = errors_of({0: values, 1: zero}, table)
        base += 1 if old_errors == [0, 8] and terms_above([values], k) == 0 else 0
        above += terms_above([new_values], k)
        moved = sorted(image[x] for x in old_errors)
        covariant = errors_of({0: new_values, 1: zero}, new_table) == moved
        stale_fails = errors_of({0: values, 1: zero}, new_table) != moved
        passed += 1 if covariant and stale_fails else 0
    return arm_result(base, passed, 6, above)


def eight_token_scores(ctx: dict) -> tuple:
    obj = ctx["json"]["i2_feasible_5_2.json"]
    table = dict(enumerate(obj["table"]))
    values = score_table(score_map(obj["scores"]), 5, 2)
    base = 1 if not errors_of(values, table) and terms_above(values.values(), 2) == 0 else 0
    return table, values, base


def arm_relabel(rename: Any, ctx: dict) -> dict:
    table, values, base = eight_token_scores(ctx)
    new_table = {x: rename(v) for x, v in table.items()}
    new_values = {rename(lab): row for lab, row in values.items()}
    require(sorted(new_values) == sorted(values), "EQUIV_NOT_BIJECTIVE")
    covariant = not errors_of(new_values, new_table)
    stale_fails = len(errors_of(values, new_table)) > 0
    return arm_result(base, 1 if covariant and stale_fails else 0, len(new_values),
                      terms_above(new_values.values(), 2))


def winner_margins(values: dict, table: dict) -> list:
    return [values[table[x]][x] - max(r[x] for lab, r in values.items() if lab != table[x]) for x in sorted(table)]


def arm_affine(move: Any, ctx: dict) -> dict:
    """One positive factor for all corners, plus one shift of order 2 shared by all tokens."""
    table, values, base = eight_token_scores(ctx)
    shift = [move(x, 0) for x in range(32)]
    slope = [move(x, 1) - move(x, 0) for x in range(32)]
    require(all(c > 0 for c in slope), "EQUIV_NOT_POSITIVE")
    new_values = {lab: [move(x, v) for x, v in enumerate(row)] for lab, row in values.items()}
    margins = winner_margins(values, table)
    new_margins = winner_margins(new_values, table)
    covariant = (not errors_of(new_values, table) and len(set(slope)) == 1
                 and new_margins == [slope[0] * v for v in margins])
    changed = new_margins != margins and len(set(shift)) > 1
    return arm_result(base, 1 if covariant and changed else 0, len(new_values),
                      terms_above(new_values.values(), 2))


def quadratic_shift(x: int) -> int:
    a, b, c, d, e = [imod(x >> i, 2) for i in range(5)]
    return 1 + 3 * a * b - 2 * c + 5 * d * e


def arm_table() -> dict:
    """name -> (arm, live transform, identity, number of sub-frames)."""
    return {
        "coordinate_permutation": (arm_point_map, lambda x: permute_point(x, (3, 1, 2, 0)), lambda x: x, 6),
        "bit_complementation": (arm_point_map, lambda x: x ^ 9, lambda x: x, 6),
        "label_relabeling": (arm_relabel, lambda lab: imod(lab + 3, 8), lambda lab: lab, 1),
        "positive_scaling_and_shift": (
            arm_affine, lambda x, v: Fraction(7, 3) * v + quadratic_shift(x), lambda x, v: v, 1,
        ),
    }


def evaluate_arm(spec: tuple, ctx: dict) -> dict:
    arm, live, identity, frames = spec
    moved = arm(live, ctx)
    still = arm(identity, ctx)
    return {"frames": frames, "base_passed": moved["base"], "live_passed": moved["passed"],
            "identity_passed": still["passed"], "score_functions": moved["functions"],
            "terms_above_order": moved["above"]}


def validate_arm(row: dict) -> dict:
    require(row["terms_above_order"] == 0, "EQUIV_DEGREE", "a transformed score leaves the order class")
    require(row["base_passed"] == row["frames"], "EQUIV_BASE_FAILS")
    require(row["live_passed"] == row["frames"], "EQUIV_LIVE_FAILS")
    require(row["identity_passed"] == 0, "EQUIV_VACUOUS")
    return row


def positive_controls(ctx: dict) -> list:
    """Known answers the same machinery must get right."""
    parity = {x: imod(bin(x).count("1"), 2) for x in range(4)}
    dictator = {x: imod(x, 2) for x in range(8)}
    block = {x: imod(bin(imod(x, 8)).count("1"), 2) for x in range(8)}
    split = {x: imod(x, 2) for x in range(8)}
    return [
        ["xor_square_is_obstructed", not pairs_all_separable(parity, ctx["pairs"])],
        ["single_bit_table_is_explained", pairs_all_separable(dictator, ctx["pairs"])],
        ["planted_parity_cube_gives_one_core",
         len(exchange_components(block, ctx["halves52"], 5, 2)["cores"]) == 1],
        ["planted_single_bit_gives_no_core",
         len(exchange_components(split, ctx["halves52"], 5, 2)["cores"]) == 0],
    ]


def ratio_text(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


FRAME_EXPECTED = 139
SLICE_NAMES = ("pairwise_traps", "local_half_trap", "packing_traps", "planted_repair")


def frame_key(m: int, k: int, table: dict) -> str:
    """Digest of a table with tokens renamed by first appearance."""
    names: dict = {}
    cells = [[x, names.setdefault(table[x], len(names))] for x in sorted(table)]
    return sha(json.dumps([m, k, cells], separators=(",", ":")).encode("ascii"))


def frame_list(ctx: dict, traps: list) -> list:
    """Every evaluated frame as [slice, case name, table digest]."""
    js = ctx["json"]
    frames = [["pairwise_traps", text, frame_key(3, 1, table_of(text))] for text in traps]
    frames.append(["local_half_trap", "eight_tokens",
                   frame_key(5, 2, dict(enumerate(js["i2_feasible_5_2.json"]["table"])))])
    for case in js["i2_lifted_squares.json"]["cases"]:
        k = case["k"]
        frames.append(["packing_traps", f"k{k}", frame_key(k + 3, k, lifted_table(k))])
    for case in js["i2_repair_tables.json"]["cases"]:
        frames.append(["planted_repair", case["name"], frame_key(5, 2, {x: v for x, v in case["table"]})])
    return frames


def validate_frames(frames: list) -> dict:
    """No case and no table may be counted twice."""
    require(len({name + ":" + case for name, case, _ in frames}) == len(frames), "FRAME_DUPLICATE_CASE")
    require(len({key for _, _, key in frames}) == len(frames), "FRAME_DUPLICATE_TABLE")
    require(len(frames) == FRAME_EXPECTED, "FRAME_COUNT")
    return {name: sum(1 for f in frames if f[0] == name) for name in SLICE_NAMES}


def build_verdict(ctx: dict, sections: dict) -> tuple:
    """Every score in the verdict is counted here from checks that just ran."""
    partition_report = sections["partitions_3_1"]
    traps = partition_report["traps"]
    require(sections["witness_00122101"]["four_label_table"] in traps, "FRAME_FOUR_LABEL")
    frames = frame_list(ctx, traps)
    sizes = validate_frames(frames)
    decoys = validate_decoys(run_decoys(ctx, partition_report))
    arms = {name: validate_arm(evaluate_arm(spec, ctx)) for name, spec in arm_table().items()}
    controls = positive_controls(ctx)

    records = {r["t"]: r for r in ctx["json"]["i2_partitions_3_1.json"]["records"]}
    lifted_rows = sections["lifted_squares"]["cases"]
    repair_rows = sections["repair_tables"]["cases"]
    correct = {
        "pairwise_traps": sum(1 for text in traps if not check_partition_record(records[text], text)),
        "local_half_trap": 1 if sections["feasible_5_2"]["strict_scores"] else 0,
        "packing_traps": sum(1 for r in lifted_rows if r["repair"] == 2 and r["packing"] == 1),
        "planted_repair": sum(1 for r in repair_rows if r["h"] == r["minimum_changes"]),
    }
    real = [(name, correct[name], sizes[name]) for name in SLICE_NAMES]

    hits = sum(h for _, h, _ in real)
    total = sum(n for _, _, n in real)
    decoy_hits = sum(r["correct"] for r in decoys.values())
    decoy_total = sum(r["frames"] for r in decoys.values())
    names = list(arm_table())
    base = Fraction(sum(a["base_passed"] for a in arms.values()), sum(a["frames"] for a in arms.values()))
    verdict = {
        "schema": "counterfactual_harness.verdict.v1",
        "slices": [
            {"id": name, "raw": ratio_text(Fraction(h, n)), "nop_floor": "0", "physical_ceiling": "1"}
            for name, h, n in real
        ],
        "gates": {
            "decoy_collapse": {
                "real_score": ratio_text(Fraction(hits, total)),
                "decoy_score": ratio_text(Fraction(decoy_hits, decoy_total)),
                "max_decoy_ratio": "1/10",
                "chance": "0",
            },
            "equivariance": {
                "base_score": ratio_text(base),
                "perturbed_scores": {
                    name: ratio_text(Fraction(arms[name]["live_passed"], arms[name]["frames"])) for name in names
                },
                "max_drop": "0",
                "required": names,
            },
            "positive_control": {
                "control_score": ratio_text(Fraction(sum(1 for _, ok in controls if ok), len(controls))),
                "min_control": "1",
            },
            "frame_parity": {"expected_count": FRAME_EXPECTED, "actual_count": total},
        },
    }
    extra = {
        "decoys": decoys,
        "equivariance": arms,
        "positive_controls": {name: ok for name, ok in controls},
        "frames": {"expected": FRAME_EXPECTED, "evaluated": total,
                   "distinct_tables": len({key for _, _, key in frames}), "slices": sizes},
    }
    return verdict, extra


# ---------------------------------------------------------------------- harness

GATE_KINDS = {
    "decoy_collapse": "GATE_DECOY",
    "equivariance": "GATE_EQUIVARIANCE",
    "positive_control": "GATE_POSITIVE_CONTROL",
    "frame_parity": "GATE_FRAME_PARITY",
}


def load_harness(root: Path) -> tuple:
    pkg = root.joinpath("vendor", "counterfactual_harness")
    validate_vendor({p.name: p.read_bytes() for p in pkg.iterdir() if p.is_file()})
    vendor = str(root.joinpath("vendor"))
    if vendor not in sys.path:
        sys.path.insert(0, vendor)
    import counterfactual_harness
    from counterfactual_harness import cli
    from counterfactual_harness.selftest import run_self_test

    return counterfactual_harness, cli, run_self_test


def require_grade(report: dict) -> dict:
    gates = report["gates"]
    require(sorted(gates) == sorted(GATE_KINDS), "GATE_SET")
    failed = [name for name in sorted(gates) if gates[name]["passed"] is not True]
    if failed:
        require(report["final_score"] == "0.000000000000" and report["all_gates_passed"] is False,
                "GATE_NOT_ZEROED")
        require(len(failed) == 1, "GATE_MANY")
        raise VerifyError(GATE_KINDS[failed[0]], "gate failed and the score is zero")
    require(report["all_gates_passed"] is True, "GATE_FLAG")
    require(report["final_score"] == "1.000000000000", "GATE_SCORE")
    require(report["score_is_exact"] is True, "GATE_SCORE_INEXACT")
    return {"final_score": report["final_score"], "all_gates_passed": True, "score_is_exact": True,
            "gates_passed": len(gates)}


def grade_verdict_object(verdict: Any, ch: Any) -> dict:
    raw = canonical(verdict).encode("ascii")
    return require_grade(ch.grade_verdict(ch.parse_strict_json(raw, exact=True)))


def validate_shipped_verdict(shipped: Any, rebuilt: dict) -> dict:
    require(exact_typed_eq(shipped, rebuilt), "VERDICT_MISMATCH", "shipped verdict differs from the recomputed one")
    return {"shipped_equals_recomputed": True}


def compact(payload: Any) -> Any:
    return (json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("ascii")


def validate_verdict_bytes(raw: Any, rebuilt: dict) -> dict:
    """The shipped file must be the recomputed verdict byte for byte."""
    validate_shipped_verdict(parse_json(raw), rebuilt)
    require(raw == compact(rebuilt), "VERDICT_BYTES", "same content but different bytes")
    return {"shipped_equals_recomputed": True}


def cli_grade(cli: Any, path: Path) -> tuple:
    saved = sys.stdout
    buffer = io.StringIO()
    sys.stdout = buffer
    try:
        code = cli.main(["grade", str(path)])
    finally:
        sys.stdout = saved
    return code, buffer.getvalue().encode("utf-8")


def validate_parity(api: dict, cli_code: int, cli_report: Any, raw: Any) -> dict:
    require(cli_code == 0, "PARITY_EXIT")
    expected = dict(api)
    expected["verdict_sha256"] = sha(raw)
    require(exact_typed_eq(cli_report, expected), "PARITY_MISMATCH")
    return {"cli_matches_api": True}


def validate_selftest(report: dict) -> dict:
    require(report.get("faults_planted") == 13 and report.get("faults_rejected") == 13
            and report.get("all_passed") is True, "HARNESS_SELFTEST")
    return {"planted": 13, "rejected": 13}


def run_harness(ctx: dict, verdict: dict) -> dict:
    ch, cli, run_self_test = load_harness(ctx["root"])
    path = ctx["root"].joinpath("data", "i2_verdict.json")
    raw = path.read_bytes()
    api = ch.grade_verdict(ch.parse_strict_json(raw, exact=True))
    graded = require_grade(api)
    code, out = cli_grade(cli, path)
    parity = validate_parity(api, code, parse_json(out), raw)
    return {
        "grade": graded,
        "cli_parity": parity,
        "selftest": validate_selftest(run_self_test()),
        "vendor": validate_vendor(ctx["raw"]["vendor"]),
        "verdict_sha256": sha(raw),
    }


# ---------------------------------------------------------------------- context


def load_context(root: Path, emit: bool) -> dict:
    """Read the bundle once. With emit set, the old verdict and SHA256SUMS are not used."""
    wanted = ["data/" + n for n in DATA_JSON + DATA_OTHER] + ["SHA256SUMS"]
    check_inputs(root, [n for n in wanted if not (emit and n in (VERDICT_NAME, "SHA256SUMS"))])
    inventory = read_inventory(root)
    if emit:
        inventory = sorted(set(inventory) | {VERDICT_NAME})
    validate_inventory(inventory)
    blobs = {name: root.joinpath(name).read_bytes() for name in inventory if not (emit and name == VERDICT_NAME)}

    def part(prefix: str) -> dict:
        return {n[len(prefix):]: blobs[n] for n in blobs if n.startswith(prefix)}

    raw: dict = {"data": part("data/"), "src": part("src/"), "lean": part("lean/"),
                 "vendor": part("vendor/counterfactual_harness/"), "bundle": blobs}
    validate_vendor(raw["vendor"])
    parsed = {name: parse_json(raw["data"][name]) for name in DATA_JSON if name in raw["data"]}
    return {"root": root, "inventory": inventory, "raw": raw, "json": parsed}


def check_bundle(ctx: dict) -> dict:
    """Manifest, README, Lean text and receipt, all without help from r4.sh."""
    raw = ctx["raw"]
    receipt = check_lean_receipt(ctx["root"])
    order = receipt_names(raw["data"]["i2_lean_axioms_receipt.txt"].decode("utf-8"))
    return {
        "manifest": validate_manifest(ctx["root"].joinpath("SHA256SUMS").read_bytes(), raw["bundle"]),
        "readme": check_readme(ctx["root"]),
        "lean_receipt": receipt,
        "lean_sources": validate_lean(raw["lean"], order),
    }


def compute_references(ctx: dict) -> None:
    ctx["census"] = [census_summary(4, 2), census_summary(5, 3)]
    ctx["pairs"] = separable_and_obstructed()
    ctx["halves52"] = block_halves(5, 2)
    ctx["halves42"] = block_halves(4, 2)
    ctx["box"] = box_sizes()


GATE_WORDS = ("i2_verdict", "real_score", "decoy_score", "base_score", "perturbed_scores", "control_score",
              "frame_parity")


def check_generator_scope(text: str) -> dict:
    """The generator writes raw witnesses. It may not name the verdict file or any gate field."""
    for word in GATE_WORDS:
        require(word not in text, "GENERATOR_WRITES_SCORES", word)
    return {"gate_fields_written": 0}


def run_guard(ctx: dict) -> dict:
    out = {}
    for name in SRC_FILES:
        source = ctx["raw"]["src"][name]
        check_text_hygiene(source, True)
        guard_source(source.decode("utf-8"), name)
        out[name] = "clean"
    for name in sorted(ctx["raw"]["data"]):
        check_text_hygiene(ctx["raw"]["data"][name], True)
    for name in PINNED_VENDOR_SHA256:
        check_text_hygiene(ctx["raw"]["vendor"][name], False)
    for name in LEAN_FILES:
        check_text_hygiene(ctx["raw"]["lean"][name], False)
    for name in TOP_FILES:
        check_text_hygiene(ctx["raw"]["bundle"][name], True)
    scope = check_generator_scope(ctx["raw"]["src"]["generate_i2_witnesses.py"].decode("utf-8"))
    return {"sources": out, "generator": scope, "data_files_scanned": len(ctx["raw"]["data"]),
            "vendor_files_scanned": len(PINNED_VENDOR_SHA256), "lean_files_scanned": len(LEAN_FILES),
            "top_files_scanned": len(TOP_FILES)}


def compute_sections(ctx: dict) -> dict:
    compute_references(ctx)
    js = ctx["json"]
    sections: dict = {
        "circuits": validate_census(js["i2_circuit_census.json"], ctx["census"]),
        "partitions_3_1": validate_partitions(js["i2_partitions_3_1.json"], ctx["pairs"]),
        "witness_00122101": validate_witness(js["i2_witness_3_1.json"], ctx["pairs"]),
        "feasible_5_2": validate_feasible(js["i2_feasible_5_2.json"], ctx["halves52"]),
        "gray_cycle": validate_gray(js["i2_gray_cycles.json"]),
        "lifted_squares": validate_lifted(js["i2_lifted_squares.json"]),
        "rays": validate_rays(js["i2_rays.json"]),
        "spectrum": validate_spectrum(js["i2_spectrum.json"], ctx["box"]),
        "facial_4_2": validate_facial(js["i2_facial_4_2.json"], ctx["halves42"]),
        "repair_tables": validate_repairs(js["i2_repair_tables.json"], ctx["halves52"]),
    }
    sections["circuits"]["csv"] = validate_census_csv(ctx["raw"]["data"]["i2_circuit_census.csv"], ctx["census"])
    return sections


def verify_all(root: Path, emit: bool) -> tuple:
    ctx = load_context(root, emit)
    guard = run_guard(ctx)
    bundle = {} if emit else check_bundle(ctx)
    sections = compute_sections(ctx)
    verdict, extra = build_verdict(ctx, sections)
    if emit:
        ch, _, _ = load_harness(root)
        return grade_verdict_object(verdict, ch), verdict
    js = ctx["json"]
    shipped = validate_verdict_bytes(ctx["raw"]["data"]["i2_verdict.json"], verdict)
    harness = run_harness(ctx, verdict)
    harness.update(shipped)
    traps = sections["partitions_3_1"]["traps"]
    sections["partitions_3_1"] = {k: v for k, v in sections["partitions_3_1"].items() if k != "traps"}
    sections["partitions_3_1"]["two_label_tables_decided"] = ctx["pairs"]["checked"]
    sections["partitions_3_1"]["trap_list_sha256"] = sha("\n".join(traps).encode("ascii"))
    report: dict = {
        "schema": "i2.verifier_report.v1",
        "status": "PASS",
        "inventory": {"files": len(ctx["inventory"])},
        "ast_guard": guard,
        "provenance": validate_provenance(js["i2_tandem_provenance.json"]),
        "router_log": validate_router(js["i2_ant_router_log.json"]),
        "data_sha256": {name: sha(ctx["raw"]["data"][name]) for name in sorted(ctx["raw"]["data"])},
    }
    validate_provenance_copy(ctx["raw"]["data"]["i2_tandem_provenance.json"])
    validate_bytes_pin(ctx["raw"]["data"]["i2_ant_router_log.json"], ROUTER_SHA256)
    report.update(bundle)
    report.update(sections)
    report.update(extra)
    report["harness"] = harness
    return report, verdict


# ----------------------------------------------------------------- fault suite

CLEAN_DECODER = (
    "import json\n"
    "class VerifyError(Exception):\n    pass\n"
    "def _reject_json_float(token):\n    raise VerifyError(token)\n"
    "def _reject_json_const(token):\n    raise VerifyError(token)\n"
    "value = json.loads('1', parse_float=_reject_json_float, parse_constant=_reject_json_const)\n"
)


def fault_table(ctx: dict, ch: Any, verdict: dict) -> list:
    """Rows of (name, kind, clean input, production validator, mutation)."""
    js = ctx["json"]
    raw = ctx["raw"]
    pairs, h52, h42 = ctx["pairs"], ctx["halves52"], ctx["halves42"]
    census, box = ctx["census"], ctx["box"]
    rows: list = []

    def add(name: str, kind: str, base: Any, validator: Any, mutate: Any) -> None:
        rows.append((name, kind, base, validator, mutate))

    def put(path: tuple, value: Any) -> Any:
        def mutate(obj: Any) -> Any:
            node = obj
            for step in path[:-1]:
                node = node[step]
            node[path[-1]] = value
            return obj

        return mutate

    def change(path: tuple, edit: Any) -> Any:
        def mutate(obj: Any) -> Any:
            node = obj
            for step in path[:-1]:
                node = node[step]
            node[path[-1]] = edit(node[path[-1]])
            return obj

        return mutate

    def bump(path: tuple) -> Any:
        return change(path, lambda v: v + 1)

    def cv(obj: Any) -> Any:
        return validate_census(obj, census)

    base = js["i2_circuit_census.json"]
    add("census_count", "CENSUS_COUNT", base, cv, bump(("cases", 1, "oriented_circuits")))
    add("census_size_nine", "CENSUS_SIZES", base, cv,
        change(("cases", 1, "positive_sizes"), lambda v: sorted(v + [9])))
    add("census_histogram", "CENSUS_HISTOGRAM", base, cv, bump(("cases", 0, "histogram", 0, 2)))
    add("census_digest", "CENSUS_DIGEST", base, cv, put(("cases", 0, "sha256"), "0" * 64))
    add("census_representative", "CENSUS_REPRESENTATIVE", base, cv,
        change(("cases", 0, "representatives", 0, 2), lambda v: [imod(v[0] + 1, 16)] + v[1:]))
    add("census_csv_row", "CENSUS_CSV", raw["data"]["i2_circuit_census.csv"],
        lambda b: validate_census_csv(b, census), lambda b: b.replace(b"5,3,8,8,60", b"5,3,9,8,60"))

    rec = js["i2_partitions_3_1.json"]["records"]
    text_list = set_partitions()
    feasible_at = next(i for i, r in enumerate(rec) if "s" in r and len(r["s"]) == 3)
    bad_at = next(i for i, r in enumerate(rec) if "c" in r)

    def prv(index: int) -> Any:
        return lambda obj: check_partition_record(obj, text_list[index])

    add("partition_score_zeroed", "SCORE_NOT_STRICT", rec[feasible_at], prv(feasible_at),
        change(("s", 1, 1), lambda v: [0] * len(v)))
    add("partition_label_dropped", "SCORE_LABEL_SET", rec[feasible_at], prv(feasible_at),
        change(("s",), lambda v: v[:-1]))
    add("partition_cert_weight", "CERT_NOT_ANNIHILATING", rec[bad_at], prv(bad_at), bump(("c", 0, 2)))
    add("partition_cert_negative", "CERT_SIGN", rec[bad_at], prv(bad_at), put(("c", 0, 2), -1))
    add("partition_cert_self_rival", "CERT_RIVAL", rec[bad_at], prv(bad_at),
        put(("c", 0, 1), int(rec[bad_at]["t"][rec[bad_at]["c"][0][0]])))
    add("partition_cert_empty", "CERT_EMPTY", rec[bad_at], prv(bad_at), put(("c",), []))
    add("partition_wrong_table", "PARTITION_ORDER", rec[bad_at], prv(bad_at), put(("t",), "00000000"))
    pv = lambda obj: validate_partitions(obj, pairs)
    add("partition_trap_count", "PARTITION_TOTAL", js["i2_partitions_3_1.json"], pv,
        put(("pairwise_pass_jointly_fail",), 125))
    add("partition_record_dropped", "PARTITION_COUNT", js["i2_partitions_3_1.json"], pv,
        change(("records",), lambda v: v[:-1]))

    wit = js["i2_witness_3_1.json"]
    wv = lambda obj: validate_witness(obj, pairs)
    add("witness_repair_one", "WITNESS_REPAIR", wit, wv, put(("repair",), 1))
    add("witness_packing_two", "WITNESS_PACKING", wit, wv, put(("packing",), 2))
    add("witness_core_missing", "WITNESS_INCOMPLETE", wit, wv,
        change(("minimal_obstructions",), lambda v: v[1:]))
    add("witness_four_cert", "CERT_NOT_ANNIHILATING", wit, wv, bump(("four_label", "c", 0, 2)))

    fea = js["i2_feasible_5_2.json"]
    fv = lambda obj: validate_feasible(obj, h52)
    add("eight_score_zeroed", "SCORE_NOT_STRICT", fea, fv, change(("scores", 2, 1), lambda v: [0] * len(v)))
    add("eight_degree", "SCORE_DEGREE", fea, fv, change(("scores", 2, 1), lambda v: v + [1]))
    add("eight_relabelled_corner", "SCORE_NOT_STRICT", fea, fv, change(("table", 0), lambda v: imod(v + 1, 8)))
    add("eight_false_half", "FEASIBLE_HALF", fea, fv,
        change(("candidate_halves", 0, 1), lambda v: v[:-1] + [imod(v[-1] + 1, 32)]))

    gray = js["i2_gray_cycles.json"]["cases"]
    spot = next(i for i, c in enumerate(gray) if (c["m"], c["k"]) == (4, 2))
    gv = lambda obj: check_gray_case(obj, 4, 2)
    add("gray_cycle_swapped", "GRAY_CYCLE", gray[spot], gv, change(("cycle",), lambda v: v[::-1]))
    add("gray_winner_changed", "GRAY_WINNERS", gray[spot], gv, change(("winners", 0), lambda v: imod(v + 1, 4)))
    add("gray_face_score", "GRAY_DEGREE", gray[spot], gv, bump(("faces", 3, 0, 0, 1)))
    add("gray_face_flipped", "GRAY_NOT_STRICT", gray[spot], gv,
        change(("faces", 3, 0), lambda v: [[-a for a in v[0]], [-a for a in v[1]]]))
    add("gray_small_penalty", "GRAY_PENALTY", gray[spot], gv, put(("penalty",), 1))
    add("gray_digest", "GRAY_DIGEST", gray[spot], gv, put(("faces_sha256",), "0" * 64))
    first = js["i2_gray_cycles.json"]["cases"][0]

    def shift_faces(v: list) -> list:
        return [[[a + 1 for a in part] for part in face] for face in v]

    def shift_and_reseal(obj: dict) -> dict:
        obj["faces"][0] = shift_faces(obj["faces"][0])
        obj["faces_sha256"] = faces_digest(obj["faces"])
        return obj

    fv0 = lambda obj: check_gray_case(obj, first["m"], first["k"])
    add("gray_stored_face_stale_digest", "GRAY_DIGEST", first, fv0, change(("faces", 0), shift_faces))
    add("gray_stored_face_resealed", "GRAY_STORED_FACES", first, fv0, shift_and_reseal)
    add("gray_faces_short", "GRAY_SCHEMA", first, fv0, change(("faces",), lambda v: v[:-1]))
    add("gray_total", "GRAY_TOTAL", js["i2_gray_cycles.json"], validate_gray, bump(("total_deletions",)))

    lift = js["i2_lifted_squares.json"]["cases"]

    def lv(k: int) -> Any:
        return lambda obj: check_lifted_case(obj, k)

    add("lift_high_degree_term", "LIFT_DEGREE", lift[1], lv(2),
        change(("polynomial",), lambda v: v + [[7, 1]]))
    add("lift_coefficient", "LIFT_FORMULA", lift[2], lv(3), bump(("polynomial", 0, 1)))
    add("lift_one_error_claim", "LIFT_ERRORS", lift[2], lv(3), put(("errors",), [0]))
    add("lift_square_sign", "LIFT_SIGNS", lift[2], lv(3), change(("squares", 0, 0, 1), lambda v: -v))
    add("lift_square_weight", "LIFT_ANNIHILATE", lift[2], lv(3), change(("squares", 0, 0, 1), lambda v: 2 * v))
    add("lift_private_point", "LIFT_PRIVATE", lift[3], lv(4), bump(("private_points", 0)))
    add("lift_rank", "LIFT_RANK", lift[3], lv(4), bump(("rank",)))
    add("lift_repair_equals_packing", "LIFT_REPAIR_PACKING", lift[0], lv(1), put(("repair",), 1))

    rays = js["i2_rays.json"]
    add("ray_entry", "RAY_FORMULA", rays, validate_rays, bump(("shared_positive", 0, "rays", 0, "mu", 0, 1)))
    add("ray_shared_count", "RAY_SHARED", rays, validate_rays, bump(("shared_positive", 2, "shared_count")))
    add("ray_counts", "RAY_COUNTS", rays, validate_rays, bump(("shared_positive", 1, "rays", 1, "counts", 1)))
    add("ray_k1_array", "K1_ANNIHILATE", rays, validate_rays, bump(("k1_uniqueness_break", 0, 0, 1)))
    add("ray_k1_same", "K1_NOT_A_BREAK", rays, validate_rays,
        change(("k1_uniqueness_break",), lambda v: [v[0], v[0]]))
    add("ray_family_size", "FAMILY_MISMATCH", rays, validate_rays, bump(("families", 0, "counts", 0)))

    spec = js["i2_spectrum.json"]
    sv = lambda obj: validate_spectrum(obj, box)
    add("spectrum_count", "SPECTRUM_COUNT", spec, sv, put(("falsified", 0, "positive"), 44))
    add("spectrum_input", "SPECTRUM_INPUT", spec, sv, bump(("falsified", 1, "shift")))
    add("spectrum_box", "SPECTRUM_BOX", spec, sv,
        change(("box_k4", "positive_sizes_below_22"), lambda v: v + [21]))

    facial = js["i2_facial_4_2.json"]
    face_at = next(i for i, r in enumerate(facial["records"]) if "f" in r)
    non_at = next(i for i, r in enumerate(facial["records"]) if "n" in r)
    xv = lambda obj: validate_facial(obj, h42)
    add("facial_functional", "FACIAL_FUNCTIONAL", facial, xv,
        change(("records", face_at, "f"), lambda v: [0] * len(v)))
    add("facial_witness", "FACIAL_WITNESS", facial, xv,
        change(("records", non_at, "n"), lambda v: v[:-1] + [imod(v[-1] + 1, 16)]))
    add("facial_total", "FACIAL_TOTAL", facial, xv, bump(("faces",)))

    rep = js["i2_repair_tables.json"]["cases"]
    rv = lambda obj: check_repair_case(obj, h52)
    add("repair_h_wrong", "REPAIR_H", rep[5], rv, put(("h",), 3))
    add("repair_overlap", "REPAIR_NOT_DISJOINT", rep[5], rv,
        change(("obstructions",), lambda v: [v[0]] + v))
    add("repair_too_few_deletions", "REPAIR_DELETIONS", rep[4], rv,
        change(("hamming_deleted",), lambda v: v[:-1]))
    add("repair_scores", "SCORE_NOT_STRICT", rep[3], rv,
        change(("hamming_scores", 1, 1), lambda v: [0] * len(v)))
    add("repair_weighted_cost", "REPAIR_WEIGHTED_COST", rep[2], rv, bump(("weighted_cost",)))
    add("repair_negative_cost", "REPAIR_COSTS", rep[2], rv, put(("costs", 0, 1), -1))
    add("repair_core_missing", "REPAIR_DELETIONS", rep[5], rv,
        drop_one_core)
    add("exchange_cap", "EXCHANGE_CAP", {x: 0 for x in range(4)},
        lambda t: exchange_components(t, h52, 5, 2), lambda t: {x: 0 for x in range(5)})
    add("repair_case_dropped", "REPAIR_CASE_SET", js["i2_repair_tables.json"],
        lambda obj: validate_repairs(obj, h52), change(("cases",), lambda v: v[:-1]))

    prov = js["i2_tandem_provenance.json"]
    add("provenance_extra_key", "PROVENANCE_SCHEMA", prov, validate_provenance, put(("extra",), 1))
    add("provenance_exit_bool", "PROVENANCE_STEPS", prov, validate_provenance, put(("steps", 0, "exit_code"), False))
    add("provenance_clean_room", "PROVENANCE_CLEAN_ROOM", prov, validate_provenance,
        put(("clean_room_verifier_required",), "none"))
    router = js["i2_ant_router_log.json"]
    add("router_modified", "ROUTER_TASK_MODIFIED", router, validate_router, put(("task_modified",), True))
    add("router_route", "ROUTER_ROUTE", router, validate_router, put(("route",), "ROUTE_GREEN"))
    add("router_extra_text", "ROUTER_SCHEMA", router, validate_router, put(("advisory",), "text"))
    add("router_timestamp", "ROUTER_TIMESTAMP", router, validate_router, put(("timestamp",), "2026-12-27"))
    add("router_model", "ROUTER_MODEL", router, validate_router, put(("model_family",), "other"))
    add("copy_bytes", "COPY_DIGEST", raw["data"]["i2_tandem_provenance.json"],
        validate_provenance_copy, lambda b: b[:-2] + b" }\n")

    partition_report = validate_partitions(js["i2_partitions_3_1.json"], pairs)
    decoys = run_decoys(ctx, partition_report)
    add("decoy_survives", "DECOY_NOT_DEFEATED", decoys, validate_decoys, put(("pairwise_only", "correct"), 1))
    for name, spec_row in arm_table().items():
        arm, live, identity, frames = spec_row
        add("identity_" + name, "EQUIV_LIVE_FAILS", spec_row,
            lambda s: validate_arm(evaluate_arm(s, ctx)), lambda s: (s[0], s[2], s[2], s[3]))
    add("vacuous_arm", "EQUIV_VACUOUS", arm_table()["label_relabeling"],
        lambda s: validate_arm(evaluate_arm(s, ctx)), lambda s: (s[0], s[1], s[1], s[3]))

    affine = arm_table()["positive_scaling_and_shift"]
    points = arm_table()["bit_complementation"]
    av = lambda s: validate_arm(evaluate_arm(s, ctx))
    add("arm_corner_factor", "EQUIV_DEGREE", affine, av,
        lambda s: (s[0], lambda x, v: Fraction(2 + bin(x).count("1"), 3) * v, s[2], s[3]))
    add("arm_cubic_shift", "EQUIV_DEGREE", affine, av,
        lambda s: (s[0], lambda x, v: 2 * v + (1 if x & 7 == 7 else 0), s[2], s[3]))
    add("arm_two_corner_swap", "EQUIV_DEGREE", points, av,
        lambda s: (s[0], lambda x: {0: 1, 1: 0}.get(x, x), s[2], s[3]))
    add("arm_negative_factor", "EQUIV_NOT_POSITIVE", affine, av, lambda s: (s[0], lambda x, v: -v, s[2], s[3]))
    add("arm_not_bijective", "EQUIV_NOT_BIJECTIVE", points, av, lambda s: (s[0], lambda x: x | 1, s[2], s[3]))
    add("arm_base_fails", "EQUIV_BASE_FAILS", evaluate_arm(points, ctx), validate_arm, put(("base_passed",), 5))

    frames = frame_list(ctx, partition_report["traps"])
    four = wit["four_label"]["table"]
    renamed = four.replace("0", "9").replace("1", "0").replace("9", "1")
    add("frame_case_twice", "FRAME_DUPLICATE_CASE", frames, validate_frames,
        lambda v: v + [["pairwise_traps", four, frame_key(3, 1, table_of(four))]])
    add("frame_table_renamed", "FRAME_DUPLICATE_TABLE", frames, validate_frames,
        lambda v: v + [["pairwise_traps", renamed, frame_key(3, 1, table_of(renamed))]])
    add("frame_dropped", "FRAME_COUNT", frames, validate_frames, lambda v: v[:-1])

    grade = lambda obj: grade_verdict_object(obj, ch)
    add("gate_decoy_zero", "GATE_DECOY", verdict, grade, put(("gates", "decoy_collapse", "decoy_score"), "9/10"))
    add("gate_equivariance_zero", "GATE_EQUIVARIANCE", verdict, grade,
        put(("gates", "equivariance", "perturbed_scores", "label_relabeling"), "1/2"))
    add("gate_positive_control_zero", "GATE_POSITIVE_CONTROL", verdict, grade,
        put(("gates", "positive_control", "control_score"), "3/4"))
    add("gate_frame_parity_zero", "GATE_FRAME_PARITY", verdict, grade,
        put(("gates", "frame_parity", "actual_count"), FRAME_EXPECTED - 1))
    add("verdict_type", "VERDICT_MISMATCH", verdict, lambda obj: validate_shipped_verdict(obj, verdict),
        put(("gates", "frame_parity", "actual_count"), str(FRAME_EXPECTED)))

    packed = compact(verdict)
    vb = lambda b: validate_verdict_bytes(b, verdict)
    add("verdict_extra_lf", "VERDICT_BYTES", packed, vb, lambda b: b + b"\n")
    add("verdict_spacing", "VERDICT_BYTES", packed, vb, lambda b: b.replace(b":", b": ", 1))
    add("verdict_crlf", "JSON_CRLF", packed, vb, lambda b: b.replace(b"\n", b"\r\n"))
    add("generator_scores", "GENERATOR_WRITES_SCORES", raw["src"]["generate_i2_witnesses.py"].decode("utf-8"),
        check_generator_scope, lambda t: t + '\nPERTURBED = {"perturbed_scores": "1"}\n')

    sums = ctx["root"].joinpath("SHA256SUMS").read_bytes()
    mv = lambda b: validate_manifest(b, raw["bundle"])
    add("manifest_bad_utf8", "MANIFEST_UTF8", sums, mv, lambda b: b"\xff" + b)
    add("manifest_crlf", "MANIFEST_LINE_END", sums, mv, lambda b: b.replace(b"\n", b"\r\n"))
    add("manifest_junk", "MANIFEST_LINE", sums, mv, lambda b: b + b"junk\n")
    add("manifest_line_dropped", "MANIFEST_FILE_SET", sums, mv, lambda b: b.split(b"\n", 1)[1])
    add("manifest_digest", "MANIFEST_DIGEST", sums, mv, lambda b: b"0" * 64 + b[64:])

    lean = raw["lean"]
    order = receipt_names(raw["data"]["i2_lean_axioms_receipt.txt"].decode("utf-8"))
    nv = lambda v: validate_lean(v, order)

    def swap(name: str, old: Any, new: Any) -> Any:
        return change((name,), lambda b: b.replace(old, new, 1))

    line_a, line_b = b"#print axioms I2.low_zero\n", b"#print axioms I2.low_congr\n"
    module = "TopIdObstructions/TwoLabel.lean"
    add("lean_extra_file", "LEAN_FILE_SET", lean, nv, put(("Unexpected.lean",), b"\n"))
    add("lean_quoted_import", "LEAN_QUOTED_NAME", lean, nv,
        swap(module, b"import ", "import \u00abLean\u00bb\nimport ".encode("utf-8")))
    add("lean_plain_import", "LEAN_BANNED_TOKEN", lean, nv, swap(module, b"import ", b"import Lean\nimport "))
    add("lean_init_import", "LEAN_IMPORT", lean, nv, swap(module, b"import ", b"import Init.Data\nimport "))
    add("lean_open_comment", "LEAN_COMMENT", lean, nv, change((module,), lambda b: b + b"/- open\n"))
    add("lean_crlf", "LEAN_CRLF", lean, nv, change((module,), lambda b: b + b"\r\n"))
    add("lean_check_order", "LEAN_CHECK_ORDER", lean, nv, swap("Check.lean", line_a + line_b, line_b + line_a))
    add("lean_auto_implicit_comment", "LEAN_AUTO_IMPLICIT", lean, nv,
        swap("lakefile.toml", b"autoImplicit = false", b"# autoImplicit = false"))
    add("lean_warnings_comment", "LEAN_WARNINGS", lean, nv,
        swap("lakefile.toml", b"moreLeanArgs", b"# moreLeanArgs"))
    add("lean_config_line", "LEAN_CONFIG", lean, nv, change(("lakefile.toml",), lambda b: b + b"testDriver = 'x'\n"))
    add("lean_toolchain", "LEAN_TOOLCHAIN", lean, nv, swap("lean-toolchain", b"v4.36.0", b"v4.35.0"))
    add("lean_package", "LEAN_PACKAGES", lean, nv, swap("lake-manifest.json", b"[]", b"[1]"))
    add("lean_priority_change", "LEAN_TREE_PIN", lean, nv,
        change((module,), lambda b: b + b"attribute [instance 901] I2.memDec\n"))

    selftest = {"faults_planted": 13, "faults_rejected": 13, "all_passed": True}
    add("selftest_miss", "HARNESS_SELFTEST", selftest, validate_selftest, put(("faults_rejected",), 12))
    add("vendor_byte", "VENDOR_DIGEST", raw["vendor"], validate_vendor, change(("core.py",), lambda b: b + b"\n"))
    add("vendor_missing", "VENDOR_FILE_SET", raw["vendor"], validate_vendor,
        lambda v: {k: b for k, b in v.items() if k != "LICENSE"})
    add("inventory_extra", "INVENTORY_MISMATCH", ctx["inventory"], validate_inventory,
        lambda v: v + ["src/extra.py"])
    add("inventory_extra_lean", "INVENTORY_MISMATCH", ctx["inventory"], validate_inventory,
        lambda v: sorted(v + ["lean/Unexpected.lean"]))

    add("json_float", "JSON_FLOAT", b'{"a":1}\n', parse_json, lambda b: b.replace(b"1", b"0.5"))
    add("json_nan", "JSON_CONSTANT", b'{"a":1}\n', parse_json, lambda b: b.replace(b"1", b"NaN"))
    add("json_duplicate", "JSON_DUPLICATE_KEY", b'{"a":1,"b":2}\n', parse_json,
        lambda b: b.replace(b'"b"', b'"a"'))
    add("json_crlf", "JSON_CRLF", b'{"a":1}\n', parse_json, lambda b: b.replace(b"\n", b"\r\n"))
    add("hygiene_host_path", "HYGIENE_HOST_PATH", b"ok\n", lambda b: check_text_hygiene(b, True) or {"ok": 1},
        lambda b: (host_needles()[0] + "x\n").encode("utf-8"))
    add("hygiene_em_dash", "HYGIENE_EM_DASH", b"ok\n", lambda b: check_text_hygiene(b, True) or {"ok": 1},
        lambda b: ("\u2014\n").encode("utf-8"))

    readme = ctx["root"].joinpath("README.md").read_bytes()
    add("readme_byte", "README_PIN", readme, validate_readme, lambda b: b + b"x\n")
    add("readme_crlf", "README_FORMAT", readme, validate_readme, lambda b: b + b"\r\n")
    receipt = ctx["root"].joinpath("data", "i2_lean_axioms_receipt.txt").read_bytes()
    text = receipt.decode("utf-8")

    def line(extra: str) -> Any:
        return lambda t: extra + "\n" + t

    add("receipt_pin", "RECEIPT_PIN", receipt, validate_receipt_pin, lambda b: b"\n" + b)
    add("receipt_exit", "RECEIPT_EXIT_LINE", text, validate_receipt_text,
        lambda t: t.replace("leanchecker_fresh_exit=0", "leanchecker_fresh_exit=1"))
    for word in FORBIDDEN_AXIOM_WORDS:
        add("receipt_" + word.replace(".", "_"), "RECEIPT_FORBIDDEN_AXIOM", text, validate_receipt_text,
            line(f"'I2.bad' depends on axioms: [{word}]"))
    add("receipt_other_axiom", "RECEIPT_AXIOM_SET", text, validate_receipt_text,
        line("'I2.bad' depends on axioms: [propext, I2.myAxiom]"))
    twice = "'I2.dup' does not depend on any axioms\n"
    add("receipt_duplicate", "RECEIPT_DUPLICATE_NAME", text, validate_receipt_text,
        lambda t: twice + twice + t)
    add("receipt_junk", "RECEIPT_LINE_FORMAT", text, validate_receipt_text, line("warning: something"))
    add("receipt_short", "RECEIPT_TOO_SHORT", text, validate_receipt_text,
        lambda t: "'I2.only' does not depend on any axioms\nleanchecker_fresh_exit=0\n")

    def probe(name: str, kind: str, clean: str, bad: str) -> None:
        add("ast_" + name, kind, clean, guard_source, lambda _: bad)

    head = "import json\n"
    probe("loads_parse_float_none", "AST_JSON_DECODER", CLEAN_DECODER,
          head + 'json.loads("0.5", parse_float=None)\n')
    probe("loads_alias", "AST_JSON_DECODER", CLEAN_DECODER, CLEAN_DECODER + "decode = json.loads\n")
    probe("json_alias_object", "AST_JSON_DECODER", CLEAN_DECODER, CLEAN_DECODER + "j = json\n")
    probe("star_kwargs", "AST_STAR_KWARGS", "reader(handle)\n", "reader(handle, **options)\n")
    probe("reject_rebound", "AST_REJECT_REBIND", CLEAN_DECODER, CLEAN_DECODER + "_reject_json_float = str\n")
    probe("reject_shadowed", "AST_REJECT_REBIND", CLEAN_DECODER,
          CLEAN_DECODER + "def f(_reject_json_const):\n    return 1\n")
    probe("reject_returns", "AST_REJECT_REBIND", CLEAN_DECODER,
          CLEAN_DECODER.replace("    raise VerifyError(token)\ndef _reject_json_const",
                                "    return 0\ndef _reject_json_const"))
    probe("builtins_pow", "AST_BANNED_NAME", "p = ipow\n", "p = __builtins__.pow\n")
    probe("pow_param", "AST_BANNED_NAME", "def f(p):\n    return ipow(2, p)\n",
          "def f(p):\n    return pow(2, -1, p)\n")
    probe("pow_listcomp", "AST_BANNED_NAME", "[ipow(2, p) for p in (5, 7)]\n", "[pow(2, -1, p) for p in (5, 7)]\n")
    probe("literal_eval", "AST_BANNED_NAME", "import ast\nast.parse('1')\n",
          'import ast\nast.literal_eval("0.5")\n')
    probe("csv_quoting", "AST_QUOTING", "reader(handle)\n", "reader(handle, quoting=2)\n")
    probe("path_stat", "AST_BANNED_NAME", 'Path(".").resolve()\n', 'Path(".").stat()\n')
    probe("path_getmtime", "AST_BANNED_NAME", "import os\nx = os.path.basename('a')\n",
          "import os\nx = os.path.getmtime('a')\n")
    probe("mtime", "AST_BANNED_NAME", "x = info.size\n", "x = info.st_mtime\n")
    probe("getattr", "AST_BANNED_NAME", "x = a.b\n", "x = getattr(a, 'b')\n")
    probe("eval", "AST_BANNED_NAME", "x = int('1')\n", "x = eval('1')\n")
    probe("sys_modules", "AST_BANNED_NAME", "import sys\nsys.path\n", "import sys\nsys.modules['json']\n")
    probe("float_call", "AST_BANNED_NAME", "x = int('1')\n", "x = float('1')\n")
    probe("dunder_truediv", "AST_BANNED_NAME", "x = a.__floordiv__(b)\n", "x = a.__truediv__(b)\n")
    probe("fromhex", "AST_BANNED_NAME", "x = int('a', 16)\n", "x = bytes.fromhex('00')\n")
    probe("division", "AST_DIV", "x = a // b\n", "x = a / b\n")
    probe("power", "AST_POW", "x = a * a\n", "x = a ** 2\n")
    probe("aug_division", "AST_AUG_DIV_POW", "x //= 2\n", "x /= 2\n")
    probe("aug_power", "AST_AUG_DIV_POW", "x *= 2\n", "x **= 2\n")
    probe("float_literal", "AST_FLOAT_LITERAL", "x = 1\n", "x = 0.5\n")
    probe("complex_literal", "AST_FLOAT_LITERAL", "x = 1\n", "x = 1j\n")
    probe("bare_assert", "AST_ASSERT", "require(x)\n", "assert x\n")
    probe("aliased_json", "AST_IMPORT", "import json\n", "import json as j\n")
    probe("wildcard", "AST_IMPORT", "from pathlib import Path\n", "from pathlib import *\n")
    probe("disallowed_import", "AST_IMPORT", "import io\n", "import math\n")
    probe("from_json", "AST_IMPORT", "import json\n", "from json import dumps\n")
    return rows


def drop_one_core(case: dict) -> dict:
    """Claim a smaller h while keeping the old deletion list."""
    case["obstructions"] = case["obstructions"][1:]
    case["h"] = case["h"] - 1
    return case


def verify_r9_ast_regressions(ctx: dict) -> None:
    """Closed-world R9 AST regression battery on both production Python files."""
    gen_src = ctx["raw"]["src"]["generate_i2_witnesses.py"].decode("utf-8")
    ver_src = ctx["raw"]["src"]["verify_i2_topid.py"].decode("utf-8")
    probes = (
        ("ver_fstring_float", "verify_i2_topid.py", ver_src + '\n_s = f"{9007199254740993:.0f}"\n'),
        ("gen_fstring_float", "generate_i2_witnesses.py", gen_src + '\n_s = f"{9007199254740993:.0f}"\n'),
        ("ver_pct_frac", "verify_i2_topid.py", ver_src + '\n_s = "%.17g" % Fraction(1, 10)\n'),
        ("ver_utf7_mod", "verify_i2_topid.py", ver_src + "\ndef _f(a: int, p):\n    return a % p\n_s = _f(str(b'+ACU-.0f', 'utf-7'), 9007199254740993)\n"),
        ("gen_utf7_mod", "generate_i2_witnesses.py", gen_src + "\ndef _f(a: int, p):\n    return a % p\n_s = _f(str(b'+ACU-.0f', 'utf-7'), 9007199254740993)\n"),
        ("ver_decode_utf7", "verify_i2_topid.py", ver_src + "\n_s = b'+ACU-.0f'.decode('utf-7')\n"),
        ("ver_annassign_bytes", "verify_i2_topid.py", ver_src + "\nbytes: int\n_v = bytes([37])\n"),
        ("ver_annassign_ascii", "verify_i2_topid.py", ver_src + "\nascii: int\n_v = ascii(1)\n"),
        ("ver_fwd_ascii", "verify_i2_topid.py", ver_src + "\n_v = ascii(1)\nascii = 1\n"),
        ("gen_fwd_ascii", "generate_i2_witnesses.py", gen_src + "\n_v = ascii(1)\nascii = 1\n"),
        ("ver_lex_ascii", "verify_i2_topid.py", ver_src + "\ndef _f(ascii):\n    return ascii\n_v = ascii(1)\n"),
        ("ver_type_type_3arg", "verify_i2_topid.py", ver_src + '\n_C = type(type(1))("C", (), {})\n'),
        ("ver_path_flavour", "verify_i2_topid.py", ver_src + '\n_x = Path(".")._flavour.pathmod.getmtime("README.md")\n'),
        ("gen_path_flavour", "generate_i2_witnesses.py", gen_src + '\n_x = Path(".")._flavour.pathmod.getmtime("README.md")\n'),
        ("ver_from_frac_math", "verify_i2_topid.py", ver_src + "\nfrom fractions import math\n"),
        ("ver_ast_parse_eval", "verify_i2_topid.py", ver_src + '\n_x = ast.parse("0.5", mode="eval").body.value\n'),
        ("ver_attr_store_scrub", "verify_i2_topid.py", ver_src + "\ndef _s(c):\n    c.value = 0\n"),
        ("gen_attr_store_scrub", "generate_i2_witnesses.py", gen_src + "\ndef _s(c):\n    c.value = 0\n"),
        ("ver_class_meta", "verify_i2_topid.py", ver_src + "\nclass _C(metaclass=lambda *a: None):\n    pass\n"),
        ("ver_exact_false", "verify_i2_topid.py", ver_src.replace("parse_strict_json(raw, exact=True)", "parse_strict_json(raw, exact=False)", 1)),
        ("ver_chr_ban", "verify_i2_topid.py", ver_src + "\n_c = chr(37)\n"),
        ("ver_body_pop", "verify_i2_topid.py", ver_src + "\ndef _s(n):\n    return n.body.pop()\n"),
        ("ver_live_guard_tamper", "verify_i2_topid.py", ver_src.replace('guard_source(source.decode("utf-8"), name)', 'guard_source("x = 1\\n", "snippet")', 1)),
    )
    for pname, prof, mutated in probes:
        try:
            guard_source(mutated, prof)
        except VerifyError:
            continue
        raise VerifyError("FAULT_NOT_CAUGHT", pname)


def leaf_paths(node: Any, prefix: tuple) -> list:
    if isinstance(node, dict):
        return [p for key in sorted(node) for p in leaf_paths(node[key], prefix + (key,))]
    if isinstance(node, list):
        return [p for i, item in enumerate(node) for p in leaf_paths(item, prefix + (i,))]
    return [prefix]


def tamper_every_leaf(verdict: dict) -> int:
    """Change each value of the verdict in turn. The shipped-file check must reject every one."""
    paths = leaf_paths(verdict, ())
    for path in paths:
        bad = copy.deepcopy(verdict)
        node = bad
        for step in path[:-1]:
            node = node[step]
        value = node[path[-1]]
        node[path[-1]] = value + 1 if is_int(value) else value + "0"
        try:
            validate_verdict_bytes(compact(bad), verdict)
        except VerifyError as exc:
            require(exc.kind == "VERDICT_MISMATCH", "WRONG_FAULT_KIND", exc.kind)
            continue
        raise VerifyError("FAULT_NOT_CAUGHT", "verdict leaf")
    return len(paths)


def run_faults(root: Path) -> dict:
    ctx = load_context(root, False)
    run_guard(ctx)
    verify_r9_ast_regressions(ctx)
    check_bundle(ctx)
    verdict, _ = build_verdict(ctx, compute_sections(ctx))
    validate_verdict_bytes(ctx["raw"]["data"]["i2_verdict.json"], verdict)
    leaves = tamper_every_leaf(verdict)
    ch, _, _ = load_harness(root)
    rows = fault_table(ctx, ch, verdict)
    names = [r[0] for r in rows]
    require(len(set(names)) == len(names), "FAULT_NAMES")
    results = []
    twins = 0
    for name, kind, base, validator, mutate in rows:
        clone = _clone(base)
        try:
            out = validator(clone)
        except VerifyError as exc:
            raise VerifyError("CLEAN_TWIN_FAILED", f"{name}: {exc.kind}") from None
        require(out is not None, "CLEAN_TWIN_FAILED", name)
        twins += 1
        planted = mutate(_clone(base))
        try:
            validator(planted)
        except VerifyError as exc:
            require(exc.kind == kind, "WRONG_FAULT_KIND", f"{name}: expected {kind}, got {exc.kind}")
        else:
            raise VerifyError("FAULT_NOT_CAUGHT", name)
        results.append({"name": name, "kind": kind})
    return {
        "schema": "i2.fault_report.v1",
        "status": "PASS",
        "faults_total": len(rows),
        "faults_passed": len(results),
        "clean_twins_passed": twins,
        "distinct_kinds": len({r["kind"] for r in results}),
        "verdict_leaves_tampered": leaves,
        "results": results,
    }


def _clone(value: Any) -> Any:
    """Deep copy of data; the arm tuples hold functions, which copy by reference."""
    return copy.deepcopy(value)


# ------------------------------------------------------------------------- main


def inside_bundle(target: Path, root: Path) -> bool:
    resolved = target.resolve()
    for node in [resolved] + list(resolved.parents):
        if node == root or (node.exists() and os.path.samefile(node, root)):
            return True
    return False


def main(argv: list | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact read-only verifier for the I2 study.")
    parser.add_argument("--fault-test", action="store_true", help="run the planted fault suite")
    parser.add_argument("--out-verdict", help="also write the recomputed verdict outside the bundle")
    parser.add_argument("--emit-verdict", action="store_true",
                        help="recompute and grade the verdict from the raw witnesses and print only that")
    args = parser.parse_args(argv)
    try:
        if args.out_verdict is not None:
            require(not args.fault_test and not args.emit_verdict, "ARGUMENTS")
            require(not inside_bundle(Path(args.out_verdict), ROOT), "OUTPUT_INSIDE_BUNDLE",
                    "the bundle is read-only")
        require(not (args.fault_test and args.emit_verdict), "ARGUMENTS")
        if args.fault_test:
            report = run_faults(ROOT)
        else:
            report, verdict = verify_all(ROOT, args.emit_verdict)
            if args.emit_verdict:
                sys.stdout.write(compact(verdict).decode("utf-8"))
                return 0
            if args.out_verdict is not None:
                Path(args.out_verdict).write_bytes(compact(verdict))
    except VerifyError as exc:
        sys.stdout.write(canonical({"status": "FAIL", "kind": exc.kind, "message": exc.message}))
        return 2 if exc.kind == NO_INPUT else 1
    except Exception as exc:
        sys.stdout.write(canonical({"status": "FAIL", "kind": "UNEXPECTED", "message": type(exc).__name__}))
        return 1
    sys.stdout.write(canonical(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
