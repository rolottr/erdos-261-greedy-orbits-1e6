"""Independent forward-state and binary-column replay for Erdős 261(iii)."""
import json


def forward(a):
    rows = []
    live = {}
    for j in range(1, 2001):
        after = {a: 1 << j}
        for r, starts in live.items():
            if 2*r <= 3*(j+2):
                after[2*r] = after.get(2*r, 0) | starts
            y = 2*r-3*j
            if y >= 0:
                after[y] = after.get(y, 0) | starts
                if y == a:
                    while starts:
                        k = starts.bit_length()-1
                        rows.append((a, k, j))
                        starts ^= 1 << k
        live = after
    return sorted(rows)


def periodic_bits():
    columns = [0]*128
    for j in range(1, 128):
        exp = j
        d = j
        while d % 2 == 0:
            exp += 1
            d //= 2
        columns[exp % 128] += 1
    while max(columns) > 1:
        for i in range(128):
            columns[(i+1) % 128] += columns[i]//2
            columns[i] %= 2
    return "".join(str(x) for x in reversed(columns))


def possible(j, h, a):
    values = {3*j+a}
    for i in range(1, h):
        step = 3*(j-i) << i
        values = {v for x in values if x % (1 << i) == 0 for v in (x, x+step)}
        if not values:
            break
    return any(v % (1 << h) == 0 for v in values)


if __name__ == "__main__":
    print(json.dumps({"period": periodic_bits(), "edges": forward(2)+forward(4),
                      "layers": [j for j in range(2, 2001) if possible(j, j//2, 2)],
                      "band": [(h, j, a) for h in (23, 24) for j in range(-12, 13)
                               for a in (1, 2) if possible(j, h, a)]}))
