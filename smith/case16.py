"""Finite case p=2, k=4. Pure Python, no Smith formula or third-party code."""


def line_rows():
    # Point coordinates use the order (u,v) with v varying fastest.
    for a, b in [(1, x) for x in range(16)] + [(y, 1) for y in range(0, 16, 2)]:
        for z in range(16):
            yield [int((a*u + b*v - z) % 16 == 0)
                   for u in range(16) for v in range(16)]


def eliminate():
    rows = list(line_rows())
    assert len(rows) == 384 and all(sum(row) == 16 for row in rows)
    # Each pass keeps the remaining columns in their original relative order.
    result = []
    for modulus in (8, 4, 2):
        count = 0
        while rows:
            pivot = next(((i, j) for i, row in enumerate(rows)
                          for j, entry in enumerate(row) if entry % 2), None)
            if pivot is None:
                break
            i, j = pivot
            v = rows.pop(i)
            inv = pow(v.pop(j), -1, modulus)
            v = [(x*inv) % modulus for x in v]
            for h, w in enumerate(rows):
                factor = w.pop(j)
                if factor:
                    rows[h] = [(x - factor*y) % modulus for x, y in zip(w, v)]
            count += 1
        result.append(count)
        assert all(x % 2 == 0 for row in rows for x in row)
        rows = [[x//2 for x in row] for row in rows]
    return tuple(result)


if __name__ == "__main__":
    answer = eliminate()
    print("Direct mod 8, 4, 2 pivots at q=16:", answer)
    assert answer == (96, 30, 36)
