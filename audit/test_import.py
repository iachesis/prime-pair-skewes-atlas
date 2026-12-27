"""Reject malformed numerical evidence before merging results."""
from io import StringIO
from unittest import TestCase, main
from unittest.mock import Mock

from extend import results, first_pass, valid_increment, valid_total
from reconcile import gaps, limit


class Imports(TestCase):
    def test_duplicate_initial_gap(self):
        csv = 'gap,status,cutoff,count\n'+''.join(f'{d},open,{limit},2\n' for d in gaps)
        self.assertEqual(len(first_pass(StringIO(csv))),len(gaps))
        with self.assertRaises(ValueError):
            first_pass(StringIO(csv+f'10,open,{limit},2\n'))

    def test_increment(self):
        self.assertFalse(valid_increment('crossing',limit+1,2,2))
        self.assertFalse(valid_increment('crossing',limit+1,4,2))
        self.assertTrue(valid_increment('crossing',limit+1,3,2))
        self.assertTrue(valid_increment('open',limit+1,2,2))

    def test_remaining_interval(self):
        self.assertTrue(valid_total('crossing',11,2,12,3))
        self.assertFalse(valid_total('crossing',11,2,12,4))
        self.assertFalse(valid_total('crossing',11,2,12,1))
        self.assertFalse(valid_total('open',11,2,12,2))
        self.assertTrue(valid_total('open',12,2,12,2))
        self.assertFalse(valid_total('open',12,2,12,3))

    def test_level_keys(self):
        good = f'level,10,{limit},2\nlimit,10,{limit+1},3\ncrossing,10,{limit+1},3\n'
        for extra in (f'level,10,{limit},2\n','unknown,10,5,1\n','open,12,10,1\n',f'limit,10,{limit+1},3\n'):
            path = Mock()
            path.open.return_value = StringIO(good+extra)
            with self.assertRaises(ValueError):
                results(path,{10},limit+1,True)

    def test_missing_checkpoint(self):
        path = Mock()
        path.open.return_value = StringIO(f'limit,10,{limit+1},3\ncrossing,10,{limit+1},3\n')
        with self.assertRaises(ValueError):
            results(path,{10},limit+1,True)


if __name__=='__main__':
    main()
