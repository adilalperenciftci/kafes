import argparse
import json
import random
import subprocess
import sys
from pathlib import Path


PAIRS = ((0, 0), (0, 1), (1, 0), (1, 1))


def decode(code):
    return tuple(((code >> (2 * index)) & 1, (code >> (2 * index + 1)) & 1)
                 for index in range(8))


def closure(program, initial):
    seen = set(initial)
    waiting = list(seen)
    while waiting:
        left, right = waiting.pop()
        for public in (0, 1):
            for secret_left in (0, 1):
                for secret_right in (0, 1):
                    next_left, output_left = program[left * 4 + public * 2 + secret_left]
                    next_right, output_right = program[right * 4 + public * 2 + secret_right]
                    if output_left != output_right:
                        return None
                    successor = (next_left, next_right)
                    if successor not in seen:
                        seen.add(successor)
                        waiting.append(successor)
    return seen


def exchange(process, request):
    process.stdin.write(json.dumps(request, separators=(',', ':')) + '\n')
    process.stdin.flush()
    reply = process.stdout.readline()
    if not reply:
        raise RuntimeError(f'kapi stopped unexpectedly: {process.stderr.read()}')
    return json.loads(reply)


def compare(executable, transition_count, output_file):
    programs = [decode(code) for code in range(65536)]
    safe_codes = [code for code, program in enumerate(programs)
                  if closure(program, ((0, 0),)) is not None]
    process = subprocess.Popen([str(executable)], stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               text=True, bufsize=1)
    differences = []
    try:
        for code in range(65536):
            response = exchange(process, {'action': 'inspect', 'program': code})
            expected = closure(programs[code], ((0, 0),)) is not None
            if response.get('safe') is not expected:
                differences.append({'kind': 'program', 'code': code, 'response': response})

        generator = random.Random(7)
        rejected = 0
        for index in range(transition_count):
            old_code, new_code = generator.choice(safe_codes), generator.choice(safe_codes)
            start = exchange(process, {'action': 'start', 'program': old_code})
            if not start.get('accepted'):
                differences.append({'kind': 'start', 'code': old_code, 'response': start})
                continue
            relation = [pair for bit, pair in enumerate(PAIRS)
                        if (start['certificate'] >> bit) & 1]
            expected = closure(programs[new_code], relation) is not None
            update = exchange(process, {'action': 'update', 'program': new_code,
                                        'migration': 2})
            rejected += not update.get('accepted', False)
            if update.get('accepted') is not expected:
                if len(differences) < 30:
                    differences.append({'kind': 'transition', 'index': index,
                                        'old': old_code, 'new': new_code,
                                        'certificate': start['certificate'],
                                        'expected': expected, 'response': update})

        summary = {'programs': 65536, 'safe_programs_python': len(safe_codes),
                   'transitions': transition_count, 'rejected_transitions': rejected,
                   'differences': differences}
        output_file.parent.mkdir(parents=True, exist_ok=True)
        output_file.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + '\n',
                               encoding='utf-8')
        return summary
    finally:
        process.stdin.close()
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            process.terminate()
            process.wait(timeout=10)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--exe', type=Path,
                        default=Path(__file__).resolve().parents[1] / 'lean/.lake/build/bin/kapi')
    parser.add_argument('--pairs', type=int, default=200000)
    parser.add_argument('--out', type=Path,
                        default=Path(__file__).resolve().parent / 'result.json')
    arguments = parser.parse_args()
    result = compare(arguments.exe, arguments.pairs, arguments.out)
    print(json.dumps(result, ensure_ascii=False))
    if result['safe_programs_python'] != 2128 or result['differences']:
        sys.exit(1)


if __name__ == '__main__':
    main()
