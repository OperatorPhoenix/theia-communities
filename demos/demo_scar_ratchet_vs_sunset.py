#!/usr/bin/env python3
"""Standalone Demo D4: 21x Scar-Ratchet Fragility vs. Catalytic Sunset Unwinding."""
from __future__ import annotations

import json

from theia_communities.demos import run_demo_scar_ratchet_vs_sunset


def main() -> int:
    print(json.dumps(run_demo_scar_ratchet_vs_sunset(), indent=2, sort_keys=True, default=str))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
