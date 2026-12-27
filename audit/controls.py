"""Check small crossings, levels around word/segment boundaries and bad inputs."""
from math import isqrt
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parents[1]
    end = 5206837
    flags = bytearray([1])*(end+9)
    flags[0:2] = b'\0\0'
    for p in range(2, isqrt(end+8)+1):
        if flags[p]:
            flags[p*p::p] = bytes((end+8-p*p)//p+1)
    samples = {1, 2, 3, 5, 8, 42719, 42743, 42821, end}
    for n in (128, 8192, 2**22):
        samples.update(range(n-3, n+4))
    args = [str(end), '8', '2', '4', '6']
    want = {'crossing,8,42743,640', 'crossing,2,1369391,10744',
            'crossing,4,5206837,33480', 'open,6,5206837,66759'}
    for cmd in ([root/'scratch/stream'], [sys.executable, root/'audit/window.py']):
        data = subprocess.run([*cmd, *args], check=True, text=True, capture_output=True,
                              input=''.join(f'{x}\n' for x in sorted(samples)))
        records = data.stdout.splitlines()
        got = [r for r in records if r.startswith(('crossing,','open,'))]
        if len(got) != len(want) or set(got) != want:
            raise ValueError((cmd, got))
        print(Path(cmd[-1]).name, *sorted(got))
        if len(cmd) == 1:
            levels = [r for r in records if r.startswith('level,')]
            expected = set()
            for d in (2,4,6,8):
                count, start = 0, 1
                for q in sorted(samples):
                    count += sum(flags[p] and flags[p+d] for p in range(start,q+1))
                    expected.add(f'level,{d},{q},{count}')
                    start = q+1
            if set(levels) != expected or len(levels) != len(expected):
                raise ValueError('stream sample counts')
            print('boundary counts matched', len(levels))
        for wrong in ('0','5','1002'):
            if not subprocess.run([*cmd,'1000',wrong], input='', text=True, capture_output=True).returncode:
                raise ValueError((cmd,wrong))
        print('rejected gaps 0, 5, 1002')


if __name__ == '__main__':
    main()
