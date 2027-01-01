#!/usr/bin/env python3
"""Standalone Demo D6: Zero-Text Sybil Clone-Bloc Blocking, FVS 3.7x Credit Thaw & Pre-Cliff Triage."""
from __future__ import annotations

import json

from theia_communities.demos import run_demo_sybil_block_and_fvs_thaw


def main() -> int:
    print(json.dumps(run_demo_sybil_block_and_fvs_thaw(), indent=2, sort_keys=True, default=str))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
