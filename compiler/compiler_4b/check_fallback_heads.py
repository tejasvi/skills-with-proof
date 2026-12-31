"""Builds the 16 marker-fallback distance heads from a solved profile and prints their exact margins.

  python3 check_fallback_heads.py PROFILES.json L [L ...]
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from read_heads import marker_fallback_heads      # noqa: E402

P = json.load(open(sys.argv[1]))
for L in sys.argv[2:]:
    pr = P[L]
    H = marker_fallback_heads(pr['x'], pr['y'], list(range(1, 17)), int(L))
    r = H['rows']
    print('L %s: qn %g; LP margin %.1f' % (L, H['qn'][0], pr['M']))
    print('  min lead of the target over every other token %.1f, over the marker %.1f; lead of the marker when the target is '
          'missing %.1f (200 needed for each); max err %.1f; max size %.0f (limit 46341)' % (
              min(x['lead_over_tokens'] for x in r), min(x['lead_over_marker'] for x in r),
              min(x['marker_lead_when_missing'] for x in r), max(x['err'] for x in r), max(x['size'] for x in r)), flush=True)
