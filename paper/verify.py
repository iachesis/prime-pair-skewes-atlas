"""Check the printed table in reading order against the saved inputs."""
from pathlib import Path
import re
from subprocess import check_output
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'audit'))
from atlas import EVIDENCE, read_table


def check_table(pages, triples):
    """Compare every line with the next three triples, two on the last line.

    Some versions of pdftotext split a number at its thin spaces, so the
    comparison ignores spaces.
    """
    done = 0
    for page in pages:
        lines = [' '.join(line.split()) for line in page.splitlines()]
        header = lines.index('d pd kd d pd kd d pd kd')
        caption = ' '.join(lines[:header]).partition('Table 4.')[2]
        if 'Read each row from left to right.' not in caption:
            raise ValueError('missing reading direction in Table 4')
        for line in lines[header + 1:]:
            if not line:
                continue
            if line.startswith('d ='):
                break
            row = triples[done:done + 3]
            expected = ''.join(f"{d}{'*' if d < 10 else '†' if d <= 126 else ''}{p}{k}" for d, p, k in row)
            if not row or line.replace(' ', '') != expected:
                raise ValueError(f'printed table differs from the saved triples: {line}')
            done += len(row)
    if done != len(triples):
        raise ValueError(f'only {done} triples printed')


def verify(pdf):
    data, rows = read_table()
    if (EVIDENCE / 'atlas.csv').read_bytes() != data:
        raise ValueError('stale atlas')
    triples = [(row.d, row.p, row.k) for row in rows]
    source = ROOT / 'Crossing'
    controls = (source / 'Controls.lean').read_text().split('theorem small_controls')[0]
    known = re.findall(r'\((\d+), ⟨(\d+), (\d+)⟩\)', controls)
    if sorted(tuple(map(int, t)) for t in known) != [row for row in triples[:4] if row[0] != 6]:
        raise ValueError('different control inputs')
    lean = (source / 'Data.lean').read_text()
    if [tuple(map(int, t)) for t in re.findall(r'\((\d+), ⟨(\d+), (\d+)⟩\)', lean)] != triples[4:]:
        raise ValueError('different table_sound inputs')

    text = check_output(['pdftotext', '-layout', str(pdf), '-'], encoding='utf-8')
    pages = text.rstrip().split('\f')
    plain = ' '.join(re.sub(r'(?<=[a-z])-\n\s*(?=[a-z])', '', text).split()).casefold()
    if len(pages) != 9 or any(s in plain for s in ('private draft', 'author review', '??', 'blind')):
        raise ValueError('unexpected pagination, old notice or unresolved reference')
    body, _, disclosure = plain.partition('ai assistance disclosure.')
    if (set(re.findall(r'[\w-]+\.csv\b', body)) != {'atlas.csv'}
            or re.findall(r'[\w-]+\.csv\b', disclosure) != ['results.csv']):
        raise ValueError('unexpected data reference')
    for term in ('even gaps from 2 to 1000', 'all 500', '496 rows without an asterisk', '437 are new', 'a403210', 'aiyash', 'version 2', 'crossing.table_sound',
                 'crossing.controls_sound', '31 native equalities', 'theorem 2.1 (first crossings)',
                 'proposition 3.1 (reduction to pair events)', 'reproducibility and availability',
                 'and claude for an independent numerical check.', 'table 4 on pp. 6–9',
                 '1 000 batches of 1 000', 'doi:10.12921/cmst.2019.0000033, arxiv:1910.02636',
                 '2.237', '2.424', '2.065', '3.95 · 10−6', '4.60 · 10−6', '0.000991',
                 '0.52% 0.56%', '0.13% 0.09%', '0.06% 0.07%', 'blocksavvy', 'ashfaque'):
        if term not in plain:
            raise ValueError(f'missing in PDF: {term}')
    intro = pages[0]
    if not all(name in intro for name in ('Korevaar', 'te Riele', 'Funkhouser')):
        raise ValueError('missing comparisons in section 1')
    refs = text.partition('References')[2].partition('Table 4.')[0]
    authors = re.findall(r'^\s*\d+\.\s+([^,\n]*)', refs, re.MULTILINE)
    if len(authors) != 12 or not all(name and name[0].isalpha() for name in authors):
        raise ValueError('missing author in references')
    if authors[7:9] != ['Oleksandr Ozeran', 'Oleksandr Ozeran']:
        raise ValueError('expected the full author name in references 8 and 9')
    for label, divisor in [('All distances', 1), ('Multiples of 3', 3)]:
        line = next(s.strip() for s in pages[1].splitlines() if s.strip().startswith(label))
        expected = [sum(d % divisor == 0 and p <= 10**i for d, p, k in triples) for i in range(4, 13)]
        if list(map(int, line[len(label):].split())) != expected:
            raise ValueError(f'wrong cumulative counts for {label}')
    raw = check_output(['pdftotext', '-raw', '-f', '6', str(pdf), '-'], encoding='utf-8')
    check_table(raw.rstrip().split('\f'), triples)
    if '349 018 493 647 1 416 008 996' not in ' '.join(pages[-4].split()):
        raise ValueError('missing digit grouping in Table 4')
    notes = pages[-4].partition('d = 2*')[2]
    if not notes or re.findall(r'd = (\d+)\*', notes) != ['4', '6', '8']:
        raise ValueError('missing starred note')
    for term in ('Wolf', 'Tóth', 'BlockSavvy', '10.5281/zenodo.25645790', '10.5281/zenodo.25645765',
                 'Gap6.gap6_first_crossing_with_count', 'Gap6.gap6_first_real_crossing',
                 'Gap8.gap8_first_crossing_with_count', 'Gap8.gap8_first_real_crossing'):
        if term not in notes:
            raise ValueError(f'missing table note: {term}')
    print(f'{len(pages)} pages, 500 ordered triples, 4 starred entries, proof notes and cumulative counts verified')


if __name__ == '__main__':
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'atlas.pdf')
