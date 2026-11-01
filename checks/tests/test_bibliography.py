"""Compile bibliography fixtures with the production reader and renderer."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile
import unittest

import fitz

ROOT = Path(__file__).resolve().parents[2]


class Bibliography(unittest.TestCase):
    def fixture(self, root):
        shutil.copytree(ROOT / 'content', root / 'content')
        shutil.copytree(ROOT / 'assets/fonts', root / 'assets/fonts')
        shutil.copyfile(ROOT / 'references.bib', root / 'references.bib')
        (root / 'sample.typ').write_text(
            '#import "content/book-style.typ": book-style\n'
            '#import "content/statements.typ": bib-item\n'
            '#import "content/bibliography-style.typ": '
            'bib-group, bib-description\n'
            '#show: book-style\n'
            '#set page(header: none, footer: none, numbering: "1")\n'
            'Mention @bib:Hall1959 and again @bib:Hall1959.\n'
            '#footnote[Another mention @bib:Hall1959.]\n'
            '#pagebreak()\nSecond page @bib:Hall1959.\n'
            '#pagebreak()\n'
            '#metadata((kind: "bibliography-boundary", enter: true))\n'
            '#bib-group("Hall1959")\n'
            '#bib-item(tag: "1a")[#bib-description("Hall1959")] '
            '<bib:Hall1959>\n'
            '#bib-item(tag: "1b")[#bib-description("Ledermann1953")] '
            '<bib:Ledermann1953>\n'
            'Internal reference @bib:Hall1959.\n'
            '#metadata((kind: "bibliography-boundary", enter: false))\n')

    def run_typst(self, root, command, *extra):
        result = subprocess.run([
            'typst', command, '--root', str(root), '--ignore-system-fonts',
            '--font-path', str(root / 'assets/fonts'),
            *(['--in', str(root / 'sample.typ'), *extra]
              if command == 'eval' else [str(root / 'sample.typ'), *extra])], text=True,
            capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, '')
        return result.stdout

    def compile(self, root, name):
        self.run_typst(root, 'compile', str(root / name))
        with fitz.open(root / name) as doc:
            text = ' '.join(' '.join(p.get_text().split()) for p in doc)
            links = [link for page in doc for link in page.get_links()]
        return text, links

    def test_bib_fields_control_printed_descriptions_and_doi_links(self):
        with tempfile.TemporaryDirectory(prefix='curtis-bib-', dir='/tmp') as tmp:
            root = Path(tmp)
            self.fixture(root)
            before, _ = self.compile(root, 'before.pdf')
            self.assertIn('The theory of groups', before)
            self.assertIn('Hall, M.', before)
            self.assertIn('Macmillan', before)
            bib = (root / 'references.bib').read_text()
            bib = bib.replace('title = {The theory of groups}',
                              'title = {Bibliography mutation probe}', 1)
            bib = bib.replace('author = {Hall, M.}',
                              'author = {Changedauthor, M.}')
            bib = bib.replace('publisher = {Macmillan}',
                              'publisher = {Changed publisher},\n'
                              '  doi = {10.1234/mutation-probe}', 1)
            (root / 'references.bib').write_text(bib)
            after, links = self.compile(root, 'after.pdf')
            self.assertIn('Bibliography mutation probe', after)
            self.assertIn('Changedauthor', after)
            self.assertIn('Changed publisher', after)
            self.assertNotIn('The theory of groups', after)
            self.assertIn('https://doi.org/10.1234/mutation-probe',
                          {x.get('uri') for x in links})

    def test_backlinks_are_distinct_pages_and_exclude_internal_references(self):
        with tempfile.TemporaryDirectory(prefix='curtis-bib-', dir='/tmp') as tmp:
            root = Path(tmp)
            self.fixture(root)
            text, links = self.compile(root, 'book.pdf')
            data = json.loads(self.run_typst(root, 'eval',
                'query(metadata).map(it => (value: '
                'if type(it.value) == dictionary { '
                '(..it.value, position: it.location().position()) '
                '} else { it.value }))'))
            backlinks = [x['value'] for x in data
                         if isinstance(x['value'], dict)
                         and x['value'].get('kind') == 'page-reference']
            self.assertEqual([x['description'] for x in backlinks], ['1', '2'])
            self.assertEqual([x['target-position']['page'] for x in backlinks],
                             [1, 2])
            page_three_links = [x for x in links
                                if x.get('kind') == fitz.LINK_GOTO
                                and x.get('page') in (0, 1)]
            self.assertGreaterEqual(len(page_three_links), 2)
            numbers = [x['value']['number'] for x in data
                       if isinstance(x['value'], dict)
                       and x['value'].get('family') == 'bib']
            self.assertEqual(numbers, [['1a'], ['1b']])
            self.assertIn('1a.', text)
            self.assertIn('1b.', text)
            from pypdf import PdfWriter
            import sys
            sys.path.insert(0, str(ROOT / 'scripts'))
            from check_links import check_links, set_link_descriptions
            writer = PdfWriter(root / 'book.pdf', incremental=True)
            set_link_descriptions(writer, backlinks)
            writer.write(root / 'described.pdf')
            report = check_links(root / 'described.pdf', backlinks)
            self.assertEqual(report['semantic_references_checked'], 2)
            self.assertTrue(all(x['destination-offset-pt'] == 18
                                for x in backlinks))
            wrong = [{k: v for k, v in x.items()
                      if k != 'destination-offset-pt'} for x in backlinks]
            with self.assertRaisesRegex(AssertionError, 'wrong target height'):
                check_links(root / 'described.pdf', wrong)

    def test_related_component_and_shortjournal_changes_reach_pdf(self):
        with tempfile.TemporaryDirectory(prefix='curtis-bib-', dir='/tmp') as tmp:
            root = Path(tmp)
            self.fixture(root)
            sample = root / 'sample.typ'
            sample.write_text(sample.read_text() +
                '#bib-group("Gelfand1956")\n'
                '#bib-item[#bib-description("Gelfand1956")] '
                '<bib:Gelfand1956>\n'
                '#bib-group("Artin1924")\n'
                '#bib-item[#bib-description("Artin1924")] '
                '<bib:Artin1924>\n')
            before, _ = self.compile(root, 'before.pdf')
            self.assertIn('3-117', before)
            bib = (root / 'references.bib').read_text()
            bib = re.sub(r'(?ms)(^@article\{Gelfand1952,.*?'
                         r'pages = \{)3-117', r'\g<1>9001-9002', bib)
            bib = re.sub(r'(?ms)(^@[A-Za-z]+\{Artin1924,.*?'
                         r'shortjournal = \{)[^}]+',
                         r'\g<1>Journal mutation probe', bib)
            (root / 'references.bib').write_text(bib)
            after, _ = self.compile(root, 'after.pdf')
            self.assertIn('9001-9002', after)
            self.assertNotIn('3-117', after)
            self.assertIn('Journal mutation probe', after)

    def test_special_tags_do_not_advance_the_author_counter(self):
        with tempfile.TemporaryDirectory(prefix='curtis-bib-', dir='/tmp') as tmp:
            root = Path(tmp)
            self.fixture(root)
            (root / 'sample.typ').write_text(
                '#import "content/book-style.typ": book-style\n'
                '#import "content/statements.typ": bib-item, bib-group\n'
                '#show: book-style\n'
                '#bib-group[First author]\n'
                '#bib-item[One.] <bib:Probe2000>\n'
                '#bib-item(tag: "1a")[Inserted.] <bib:Probe2000a>\n'
                '#bib-item(tag: "1b")[Inserted.] <bib:Probe2000b>\n'
                '#bib-item[Two.] <bib:Probe2001>\n'
                '#bib-group[Second author]\n'
                '#bib-item[One.] <bib:Probe2002>\n')
            data = json.loads(self.run_typst(root, 'eval', 'query(metadata)'))
            numbers = [x['value']['number'] for x in data
                       if isinstance(x['value'], dict)
                       and x['value'].get('family') == 'bib']
            self.assertEqual(numbers, [[1], ['1a'], ['1b'], [2], [1]])

    def test_only_named_undated_manuscript_keys_are_permitted(self):
        import sys
        sys.path.insert(0, str(ROOT / 'scripts'))
        from lint_typst import label_problem
        for key in ('DeLeeuwUndated', 'ReinerUndatedA', 'ReinerUndatedB',
                    'TakahashiUndatedA', 'TakahashiUndatedB'):
            self.assertIsNone(label_problem('bib:' + key), key)
        for key in ('UnknownUndated', 'ReinerUndatedC', 'DeLeeuwUndateda'):
            self.assertIsNotNone(label_problem('bib:' + key), key)

    def test_entry_file_contains_structure_and_keys_only(self):
        source = (ROOT / 'content/80-bibliography.typ').read_text()
        keys = []
        for line in source.splitlines():
            line = line.strip()
            if (not line or line.startswith(('#import', '//', '#metadata'))
                    or line == '#heading(level: 1, numbering: none)[Bibliography]'):
                continue
            if re.fullmatch(r'#bib-group\("[A-Za-z][A-Za-z0-9]*"\)', line):
                continue
            match = re.fullmatch(
                r'#bib-item(?:\(tag: "[0-9]+[ab]?"\))?'
                r'\[#bib-description\("([A-Za-z][A-Za-z0-9]*)"\)\]'
                r' <bib:\1>', line)
            self.assertIsNotNone(match, line)
            keys.append(match[1])
        self.assertEqual(len(keys), 424)
        self.assertEqual(len(keys), len(set(keys)))
        db_keys = re.findall(r'(?m)^@[A-Za-z]+\{([^,]+),',
                             (ROOT / 'references.bib').read_text())
        self.assertTrue(set(keys) <= set(db_keys))
        related = {key.strip()
                   for group in re.findall(
                       r'(?m)^  related = \{([^}]+)\}',
                       (ROOT / 'references.bib').read_text())
                   for key in group.split(',')}
        inline = {key
                  for path in (ROOT / 'content').glob('*.typ')
                  if path.name != '80-bibliography.typ'
                  for key in re.findall(
                      r'#bib-description\(\s*"([A-Za-z0-9]+)"\s*,?\s*\)',
                                        path.read_text())}
        self.assertEqual(set(db_keys), set(keys) | related | inline,
                         'Every data record is printed, cited inline, '
                         'or a related component')
        self.assertTrue({'Hall1959', 'Kurosh1955', 'Ledermann1953',
                         'Speiser1937'} <= set(keys))


if __name__ == '__main__':
    unittest.main()
