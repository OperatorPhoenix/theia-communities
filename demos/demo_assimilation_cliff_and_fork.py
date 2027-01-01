#!/usr/bin/env python3
"""Standalone Demo D5: Eternal-September Assimilation Cliff I_max & High-V Maintainer Fork."""
from __future__ import annotations

import json

from theia_communities.demos import run_demo_assimilation_cliff_and_fork


def main() -> int:
    print(json.dumps(run_demo_assimilation_cliff_and_fork(), indent=2, sort_keys=True, default=str))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
