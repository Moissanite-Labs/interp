#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fast offline checks. No checkpoint, network, or external test runner required."""
from pathlib import Path
import sys
import unittest

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here))
    suite = unittest.defaultTestLoader.discover(str(here))
    result = unittest.TextTestRunner().run(suite)
    if not result.wasSuccessful() or not result.testsRun:
        raise SystemExit(1)
    print(f"Passed {result.testsRun} offline Fisher checks.")
