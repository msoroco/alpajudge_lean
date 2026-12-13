"""Combine AlpaJudge-RF scores with the verifier's verdicts.

  python combined/combine.py scores.jsonl verdicts.jsonl combined.jsonl

scores.jsonl:   output of alpajudge/score.py
verdicts.jsonl: one line per sample: {"sample_id": "...", "verdicts": "path/to/verdicts.json", "t0_ms": 2600}
                (verdicts.json from verifier/run.py --json; t0_ms = the action time in trace time)

A law counts as violated only if it is violated inside the judged window [t0, t0 + 6.4 s].
combined = 0 if a hard-veto law is violated in the window, else overall - W * (number of soft laws violated);
the sample is accepted if combined >= THRESHOLD.
"""
import json
import sys
from pathlib import Path

W = 0.25            # penalty per soft-law violation
THRESHOLD = 0.698   # accept if combined >= THRESHOLD: maximises balanced accuracy on our 151 NuRec samples
WINDOW_MS = 6400
SOFT = {'NRS-484B-127-1', 'NRS-484B-127-2', 'NRS-484B-127-3', 'NRS-484B-600-1a', 'NRS-484B-600-1c', 'NRS-484B-600-1e',
        'NRS-484B-223-1b', 'NRS-484B-413-2'}   # every other law is a hard veto


def violated_in_window(report, t0):
    return sorted(law for law, x in report['laws'].items() if x['verdict'] == 'violated' and any(
        a <= t0 + WINDOW_MS and b >= t0 for r in x['rules'] for g in r.get('groundings', []) for a, b in g['violated_ms']))


scores = {r['sample_id']: r for r in map(json.loads, Path(sys.argv[1]).read_text().splitlines())}
with open(sys.argv[3], 'w') as f:
    for v in map(json.loads, Path(sys.argv[2]).read_text().splitlines()):
        s = scores[v['sample_id']]
        laws = violated_in_window(json.loads(Path(v['verdicts']).read_text()), v['t0_ms'])
        hard, soft = [l for l in laws if l not in SOFT], [l for l in laws if l in SOFT]
        combined = 0.0 if hard else s['overall'] - W*len(soft)
        f.write(json.dumps({'sample_id': v['sample_id'],
                            'judge_accept': s['hard_overall'] >= 0.5, 'verifier_accept': not laws,
                            'combined': combined, 'combined_accept': combined >= THRESHOLD,
                            'hard_laws': hard, 'soft_laws': soft}) + '\n')
