# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""python3 -I tools/refresh.py [README.md]   makes assets/records.js from the list that DepositPages keeps of every Zenodo record.
Without a file it fetches the list. It stops, and changes nothing, if the list is unreadable or has become much shorter."""
import json, os, re, sys, urllib.request
URL = 'https://raw.githubusercontent.com/LoiaLabsLLC/depositpages/main/README.md'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'assets', 'records.js')
THEMES = [('Space', r'nasa|space|solar grav|rocket|fireball|palomar|throttle|powered-descent|pade|padé|dispersion|exoplanet|propcert'),
          ('Dinosaurs and Earth', r'dinosaur|missing land'), ('Ships and treasure', r'lost cargo|cliwoc|logbook'),
          ('Ancient world', r'ancient|clerks|star in 3d|patterns'), ('Machines and codes', r'hardware|winternitz|aes|tech gap|floating-point'),
          ('Everyday checks', r'published numbers|census|proteins|periodic table|magnet|radiation pressure|137|sequences fold|physics without')]
def theme(t):
    for n, p in THEMES:
        if re.search(p, t, re.I): return n
    return 'Pure mathematics'
def parse(s):
    a, b = s.find('<!-- LIST -->'), s.find('<!-- /LIST -->')
    if a < 0 or b < a: raise SystemExit('The list was not found; nothing was changed.')
    group, out = 'Papers', []
    for line in s[a:b].splitlines():
        if line.startswith('### '): group = line[4:].strip()
        m = re.match(r'- \[(.*)\]\(https://[^)]*/(\d+)/\), DOI \[(10\.5281/zenodo\.\d+)\]', line)
        if m:
            t = re.sub(r'\\(.)', r'\1', m[1])
            out.append({'id': m[2], 't': t, 'k': '3D' if group == 'Open live' else 'Paper' if group == 'Papers' else 'Code', 'th': theme(t)})
    return out
if __name__ == '__main__':
    s = open(sys.argv[1], encoding='utf-8').read() if len(sys.argv) > 1 else urllib.request.urlopen(URL, timeout=60).read().decode('utf-8')
    R = parse(s)
    old = len(json.loads(open(OUT, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';'))) if os.path.exists(OUT) else 0
    if len(R) < 10 or len(R) < .9 * old: raise SystemExit(f'Only {len(R)} records, {old} before; nothing was changed.')
    open(OUT, 'w', encoding='utf-8').write('const RECORDS = ' + json.dumps(R, ensure_ascii=False, separators=(',', ':')).replace('},{', '},\n{').replace('<', '\\u003c') + ';\n')
    print(len(R), 'records;', old, 'before')
