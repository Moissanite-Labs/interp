# SPDX-License-Identifier: MIT
"""Compact, auditable JSON. One array per prompt, in the order in prompts.py."""
import json
import re


def encode(result):
    def compact(x):
        if isinstance(x, float):
            return float(format(x, ".12g"))
        if isinstance(x, list):
            return [compact(i) for i in x]
        if isinstance(x, dict):
            return {k: compact(v) for k, v in x.items()}
        return x

    data = json.dumps(compact(result), indent=2, allow_nan=False)
    return re.sub(r"\[[\s\d,.e+\-]+\]", lambda m: "".join(m.group().split()), data) + "\n"
