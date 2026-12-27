"""Independent finite tests for the last-letter rule and tree growth.

Run with Python 3.12 and no arguments. This uses only the standard library
and the two archived Python files in this directory.
"""
from itertools import product
import sys

sys.dont_write_bytecode = True
from verify_word_lattice import OnlineWordLattice, controls, dense, require


def small_words():
    cache = {}
    count = 0
    for length in range(1, 8):
        for word in product(range(4), repeat=length):
            gram = dense(word)[3]
            if gram not in cache:
                cache[gram] = controls(gram)
            determinant, minimum, diagonal, _ = cache[gram]
            require(minimum == (2 if word[-1] in word[:-1] else 1), ('last letter', word))
            online = OnlineWordLattice()
            for letter in word:
                result = online.append(letter)
            require(result == (determinant, minimum) and online.tridiagonal == diagonal,
                    ('four-letter control', word))
            count += 1
    require(count == 21844, count)
    print(f'PASS: {count} nonempty words on four letters, lengths 1–7 '
          f'({len(cache)} distinct ordered Grams), including the last-letter rule')


def dense_det(gram):
    """Fraction-free elimination, with nonzero pivots because I + MMᵀ is positive definite."""
    rows = [list(row) for row in gram]
    previous = 1
    for k, pivot_row in enumerate(rows):
        pivot = pivot_row[k]
        require(pivot > 0, ('leading minor', k))
        for row in rows[k+1:]:
            factor = row[k]
            for j in range(k + 1, len(rows)):
                row[j], remainder = divmod(pivot * row[j] - factor * pivot_row[j], previous)
                require(remainder == 0, ('nonintegral elimination', k, j))
        previous = pivot
    return previous


def dense_minimum(gram):
    """Test every nonzero vector of Euclidean square ≤ 2 up to global sign.

    If the best value is at most 2, G ≥ I rules out any omitted improvement.
    Failure to find such a witness is itself an error for these tests.
    """
    best = min(row[i] for i, row in enumerate(gram))
    for i in range(len(gram)):
        for j in range(i):
            base = gram[i][i] + gram[j][j]
            best = min(best, base - 2*gram[i][j], base + 2*gram[i][j])
    require(best <= 2, ('no short witness', gram))
    return best


def check_cache(online, diagonal):
    """Recompute each interval from scratch by linear recurrences, including padding."""
    width = online._size
    for node in range(1, 2 * width):
        level = 1 << (node.bit_length() - 1)
        length = width // level
        start = (node - level) * length
        interval = diagonal[start:start+length]
        a, b, c, d = 1, 0, 0, 1
        for h in interval:
            a, b, c, d = h*a - c, h*b - d, a, b
        expected = (a, b, c, d), min(interval, default=None)
        require(online._tree[node] == expected, ('interval', node, width, diagonal))


def growth():
    # Long gap before the first repeat, immediate repeats, descending returns,
    # and interleaving old labels with new ones on both sides of each doubling.
    long_gap = tuple(range(33)) + (0, 0) + tuple(reversed(range(33))) + (32, 32, 32)
    interleaved = tuple(x for k in range(17) for x in (k, 0, k, k, k//2))
    mixed = tuple(range(19)) + tuple((7*i*i + 3*i + 11) % 19 for i in range(47))
    capacities = (1, 3, 33)
    count = 0
    boundaries = set()
    for word in (long_gap, interleaved, mixed):
        trees = [OnlineWordLattice(capacity=n) for n in capacities]
        for online in trees:
            check_cache(online, ())
            require((online.determinant, online.minimum_squared) == (1, None), 'empty')
        for i, letter in enumerate(word, 1):
            prefix = word[:i]
            labels, _, matrix, gram = dense(prefix)
            rank = len(labels)
            heights = dict(zip(labels, map(sum, zip(*matrix))))
            determinant, minimum = dense_det(gram), dense_minimum(gram)
            diagonal = tuple(gram[j][j] + gram[j+1][j+1] - 2*gram[j][j+1]
                             for j in range(rank - 1)) + (gram[-1][-1],)
            require(minimum == (2 if letter in prefix[:-1] else 1), ('last letter', prefix))
            for initial, online in zip(capacities, trees):
                old_size = online._size
                result = online.append(letter)
                if old_size != online._size:
                    boundaries.add(rank)
                require(online._size == 1 << (max(initial, rank) - 1).bit_length(),
                        ('capacity', initial, prefix))
                require(result == (determinant, minimum) and online.tridiagonal == diagonal,
                        ('growth', initial, prefix))
                require(online._last == heights and online.rank == rank,
                        ('column heights', initial, prefix))
                check_cache(online, diagonal)
            count += 1
    require(boundaries == {2, 3, 5, 9, 17, 33}, boundaries)
    require(count == 222, count)
    print(f'PASS: {count} higher-rank stream prefixes × {len(capacities)} capacities '
          f'({count * len(capacities)} checks), growth at ranks {sorted(boundaries)}')


if __name__ == '__main__':
    small_words()
    growth()
