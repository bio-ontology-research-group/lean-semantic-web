#!/usr/bin/env python3
"""Run native CLI OWL 2 DL reasoners on the 16-test W3C-DL-Ext suite."""
import argparse
import json
import os
import pathlib
import re
import subprocess
import time


DEFAULT_SUITE = pathlib.Path(__file__).resolve().parent


def build_command(reasoner, ofn, owx, bin_path, inventory):
    env = dict(os.environ)
    if inventory is not None and reasoner in inventory:
        spec = inventory[reasoner]
        env.update(spec.get('env', {}))
        cmd = [
            x.replace('{bin}', bin_path or spec['path'])
             .replace('{in}', ofn)
             .replace('{owlxml}', owx)
             .replace('{mem}', '16384')
            for x in spec['modes']['con']['command']
        ]
        return cmd, env
    if reasoner.startswith('km'):
        return [bin_path or 'km', 'classify', '--lines', ofn], env
    if reasoner.startswith('konclude'):
        return [bin_path or 'Konclude', 'consistency', '-i', owx], env
    if reasoner == 'rustdl':
        return [bin_path or 'rustdl', 'consistent', ofn], env
    if reasoner == 'oxidowl':
        return [bin_path or 'oxidowl', 'check', ofn], env
    if reasoner == 'sequoia':
        return [bin_path or 'sequoia', '-i', ofn], env
    raise ValueError(f'Unknown reasoner "{reasoner}"; provide --inventory or --bin')


def run_native(reasoner, suite_dir, out_dir, bin_path=None, inventory_path=None, timeout=60.0):
    suite_dir = pathlib.Path(suite_dir)
    cases_dir = suite_dir / 'cases'
    owx_dir = suite_dir / 'owx'
    out_dir = pathlib.Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    inventory = None
    if inventory_path:
        inventory = json.loads(pathlib.Path(inventory_path).read_text())['reasoners']

    manifest = json.loads((suite_dir / 'manifest.json').read_text())
    out_path = out_dir / f'native_{reasoner}.tsv'
    counts = {}
    with open(out_path, 'w') as out:
        out.write('test\tkind\toutcome\tverdict\tseconds\tdetail\n')
        for item in manifest:
            test = item['id']
            kind = item['kind']
            ofn = str(cases_dir / f'{test}.ofn')
            owx = str(owx_dir / f'{test}.owx')
            cmd, env = build_command(reasoner, ofn, owx, bin_path, inventory)
            t0 = time.time()
            outcome, verdict, detail = 'refused', '-', ''
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env)
                dt = time.time() - t0
                txt = (p.stdout or '') + '\n' + (p.stderr or '')
                if reasoner.startswith('km'):
                    dropped = 0
                    for ln in p.stdout.splitlines():
                        if ln.startswith('DROPPED '):
                            dropped = int(ln.split()[1])
                    m = re.search(r'^CONSISTENT ([01])$', p.stdout, re.M)
                    if m:
                        verdict = 'consistent' if m.group(1) == '1' else 'inconsistent'
                        if dropped > 0 and verdict == 'consistent':
                            outcome, detail = 'refused', f'DROPPED {dropped}'
                        else:
                            outcome = 'ok'
                    else:
                        outcome = 'refused'
                        detail = (p.stderr.strip().splitlines() or ['exit ' + str(p.returncode)])[0][:220]
                elif reasoner.startswith('konclude'):
                    m = re.search(r'(?i)\b(?:ontology\b.*?)?\bis (consistent|inconsistent)\b', txt)
                    if m:
                        verdict = m.group(1).lower()
                        outcome = 'ok'
                    else:
                        outcome = 'refused'
                        detail = (txt.strip().splitlines() or ['empty'])[-1][:220]
                elif reasoner == 'rustdl':
                    try:
                        j = json.loads(p.stdout)
                        if j.get('incomplete') or j.get('possibly_incomplete'):
                            outcome, detail = 'refused', 'incomplete-flag'
                        elif 'consistent' in j:
                            verdict = 'consistent' if j['consistent'] else 'inconsistent'
                            outcome = 'ok'
                        else:
                            outcome, detail = 'refused', p.stdout[:200]
                    except Exception:
                        m = re.search(r'"consistent"\s*:\s*(true|false)', txt)
                        if m:
                            verdict = 'consistent' if m.group(1) == 'true' else 'inconsistent'
                            outcome = 'ok'
                        else:
                            outcome = 'refused'
                            detail = (p.stderr.strip().splitlines() or p.stdout.strip().splitlines() or ['err'])[0][:220]
                elif reasoner == 'oxidowl':
                    m = re.search(r'Consistency check: (CONSISTENT|INCONSISTENT)', txt)
                    if m:
                        verdict = m.group(1).lower()
                        outcome = 'ok'
                    else:
                        outcome = 'refused'
                        detail = (p.stderr.strip().splitlines() or p.stdout.strip().splitlines() or ['err'])[0][:220]
                elif reasoner == 'sequoia':
                    m = re.search(r'Consistent: (Yes|No)', txt)
                    if m:
                        verdict = 'consistent' if m.group(1) == 'Yes' else 'inconsistent'
                        outcome = 'ok'
                    else:
                        outcome = 'refused'
                        detail = (p.stderr.strip().splitlines() or p.stdout.strip().splitlines() or ['err'])[0][:220]
                if outcome == 'ok':
                    if kind == 'SyntaxRejectionTest':
                        outcome = 'fail'
                        detail = 'accepted-nonregular:' + verdict
                    elif kind == 'ConsistencyTest':
                        outcome = 'pass' if verdict == 'consistent' else 'fail'
                    elif kind == 'InconsistencyTest':
                        outcome = 'pass' if verdict == 'inconsistent' else 'fail'
                elif outcome == 'refused' and kind == 'SyntaxRejectionTest':
                    outcome = 'pass'
                    verdict = 'rejected'
            except subprocess.TimeoutExpired:
                dt = timeout
                outcome = 'timeout'
            detail = detail.replace('\t', ' ').replace('\n', ' ')
            out.write(f'{test}\t{kind}\t{outcome}\t{verdict}\t{dt:.2f}\t{detail}\n')
            counts[outcome] = counts.get(outcome, 0) + 1
    print(f'NATIVE {reasoner} => {counts} ({out_path})', flush=True)


def main():
    ap = argparse.ArgumentParser(description='Run a native CLI reasoner on W3C-DL-Ext.')
    ap.add_argument('reasoner', help='Reasoner name (e.g. km-2.0.1, konclude, rustdl, oxidowl, sequoia)')
    ap.add_argument('--suite-dir', default=str(DEFAULT_SUITE), help='Path to w3c_ext directory')
    ap.add_argument('--out-dir', default=str(DEFAULT_SUITE / 'out'), help='Output TSV directory')
    ap.add_argument('--bin', dest='bin_path', default=None, help='Path to reasoner binary')
    ap.add_argument('--inventory', default=None, help='Optional JSON reasoner inventory file')
    ap.add_argument('--timeout', type=float, default=60.0, help='Per-test timeout in seconds')
    args = ap.parse_args()
    run_native(args.reasoner, args.suite_dir, args.out_dir, args.bin_path, args.inventory, args.timeout)


if __name__ == '__main__':
    main()
