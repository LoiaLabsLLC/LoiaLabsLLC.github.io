# Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
# licence terms are in the LICENSE of the record that carries it.
"""python3 -I tools/refresh.py [README.md]   makes assets/records.js from the list that DepositPages keeps of every Zenodo record.
Without a file it fetches the list. It stops, and changes nothing, if the list is unreadable or has become much shorter.
Then it asks Zenodo for the files of each record, so that a paper's link opens the PDF itself, a 3D page's link opens the page itself,
and a code record's link opens the record. Every PDF link is tried first; one that does not open sends people to the record."""
import json, os, re, sys, time, urllib.error, urllib.parse, urllib.request
URL = 'https://raw.githubusercontent.com/LoiaLabsLLC/depositpages/main/README.md'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'assets', 'records.js')
THEMES = [('Space', r'nasa|space|solar grav|rocket|fireball|palomar|throttle|powered-descent|pade|padé|dispersion|exoplanet|propcert'),
          ('Dinosaurs and Earth', r'dinosaur|missing land'), ('Ships and treasure', r'lost cargo|cliwoc|logbook'),
          ('Ancient world', r'ancient|clerks|star in 3d|patterns'), ('Machines and codes', r'hardware|winternitz|aes|tech gap|floating-point'),
          ('Everyday checks', r'published numbers|census|proteins|periodic table|magnet|radiation pressure|137|sequences fold|physics without')]
API = 'https://zenodo.org/api/records'
MINE = '25567873'                                   # any one of our records; Zenodo says who owns it
def ask(url, head=None, tries=5):
    for i in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'LoiaLabs-site/1.0', **(head or {})}), timeout=120) as q: return {k.lower(): v for k, v in q.headers.items()}, q.read(64) if head else json.load(q)
        except urllib.error.HTTPError as e:
            if e.code not in (429, 500, 502, 503, 504) or i == tries - 1: raise
        except urllib.error.URLError:
            if i == tries - 1: raise
        time.sleep(20)
def zenodo():
    """concept number -> (number of the newest version, its files)"""
    o = ask(f'{API}/{MINE}')[1]['owners'][0]; o = o['id'] if isinstance(o, dict) else o; out, page, n = {}, 1, 0
    while True:
        h = ask(API + '?' + urllib.parse.urlencode({'q': f'owners:{int(o)}', 'size': 25, 'page': page, 'sort': 'mostrecent'}))[1]['hits']
        for q in h['hits']:
            F = q.get('files') or []; F = F if isinstance(F, list) else list((F.get('entries') or {}).values())
            out.setdefault(str(q.get('conceptrecid') or q['id']), (str(q['id']), [(f.get('key') or f.get('filename'), int(f.get('size') or f.get('filesize') or 0), str(f.get('checksum') or '')) for f in F]))
        n += len(h['hits']); t = h['total']; t = t['value'] if isinstance(t, dict) else t
        if not h['hits'] or n >= t: return out
        page += 1; time.sleep(2)
SIDE = re.compile(r'supplement|appendix|companion|readme|description|sheet|cover|draft', re.I)
PICK = {'24534895': 'Cross_Domain_Technical_Note'}   # records with more than one paper in them: the one the title names
def direct(r, Z, test):
    """fills in u, the address one tap should open, and mb for a PDF; returns a line for the report"""
    if r['id'] not in Z: r['u'] = 'https://doi.org/10.5281/zenodo.' + r['id']; return 'NOT LISTED BY ZENODO, link by DOI'
    v, F = Z[r['id']]; page = f'https://zenodo.org/records/{v}'; r['u'] = page
    if r['k'] == '3D':
        L = sorted((f for f in F if f[0].lower().endswith(('.html', '.htm')) and f[1] <= 25_000_000), key=lambda f: -f[1])
        if not L: return 'no page of its own, link to the record'
        n = re.sub(r'[^A-Za-z0-9._-]', '_', L[0][0]); r['u'] = f"https://loialabs.com/depositpages/{r['id']}/" + urllib.parse.quote('page_' + n if n.lower() == 'index.html' else n)
        return f'{L[0][0]} ({len(L)} pages)'
    if r['k'] != 'Paper': return 'record ' + v
    L = sorted((f for f in F if f[0].lower().endswith('.pdf')), key=lambda f: (not f[0].startswith(PICK.get(r['id'], '\0')), bool(SIDE.search(f[0])), -f[1]))
    if not L: return 'NO PDF, link to the record. Files: ' + ', '.join(f[0] for f in F[:6])
    twin = [k for k, (_, G) in Z.items() if k != r['id'] and L[0][2] and any(f[2] == L[0][2] for f in G)]
    if twin and int(min(twin)) < int(r['id']): return f'{L[0][0]} IS THE SAME FILE AS IN {twin}, link to the record'
    u = f'{page}/files/{urllib.parse.quote(L[0][0])}'; how = f' | also in {twin}' if twin else ''
    if test:
        try: h, b = ask(u, {'Range': 'bytes=0-63'}); ok = b[:5] == b'%PDF-'; how += ' | ' + str(h.get('content-type')) + ' | ' + str(h.get('content-disposition'))[:60]
        except Exception as e: ok = False; how += f' | {e}'
        time.sleep(1.2)
        if not ok: return f'{L[0][0]} DID NOT OPEN, link to the record{how}'
    r['u'] = u; r['mb'] = max(.1, round(L[0][1] / 1e6, 1)) if L[0][1] < 1e7 else round(L[0][1] / 1e6); return f"{L[0][0]} {r['mb']} MB{how}" + (f" | of {len(L)}: " + ', '.join(f[0] for f in L[1:]) if len(L) > 1 else '')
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
    s = open(sys.argv[1], encoding='utf-8').read() if len(sys.argv) > 1 and not sys.argv[1].startswith('-') else urllib.request.urlopen(URL, timeout=60).read().decode('utf-8')
    R = parse(s)
    old = len(json.loads(open(OUT, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';'))) if os.path.exists(OUT) else 0
    if len(R) < 10 or len(R) < .9 * old: raise SystemExit(f'Only {len(R)} records, {old} before; nothing was changed.')
    try:
        Z = zenodo(); lines = [f"{r['id']} {r['k']}: {direct(r, Z, '--no-test' not in sys.argv)}" for r in R]
        open(os.path.join(os.path.dirname(OUT), '..', 'tools', 'links.txt'), 'w', encoding='utf-8').write(f'{len(Z)} records at Zenodo. What one tap opens, by record number:\n' + '\n'.join(lines) + '\n')
    except Exception as e:                          # Zenodo is away: keep the links we had
        print('Zenodo did not answer:', e); prev = {r['id']: r for r in json.loads(open(OUT, encoding='utf-8').read().split('=', 1)[1].rstrip().rstrip(';'))}
        for r in R:
            for q in ('u', 'mb'):
                if q in prev.get(r['id'], {}): r[q] = prev[r['id']][q]
    open(OUT, 'w', encoding='utf-8').write('const RECORDS = ' + json.dumps(R, ensure_ascii=False, separators=(',', ':')).replace('},{', '},\n{').replace('<', '\\u003c') + ';\n')
    print(len(R), 'records;', old, 'before')
