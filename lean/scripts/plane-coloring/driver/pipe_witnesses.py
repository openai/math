"""Index the decoded pipes and choose witnesses for their local symmetries."""

from functools import cache

from .tables import (
    PAIR_MASKS,
    PERMUTATIONS,
    act,
    dense,
    indexed_pipes,
    pipe_systems,
    received,
    spines,
    witnesses,
)


@cache
def signature(ty, frame):
    """Ordering key for a transported type, as in `SoundProof.sigKey`."""
    palette = witnesses()["types"][ty]["palette"]
    marked = 3 if ty == 3 else 0
    next_bits = 0
    if ty < 2:
        size = palette.bit_count()
        perm = PERMUTATIONS[frame // 2]
        for i in range(size):
            a, b = perm[i], perm[(i + 1) % size]
            if frame % 2:
                a, b = b, a
            # Concatenate bits in lexicographic order on the color pairs (a, b).
            next_bits |= 1 << (35 - 6 * a - b)
    return act(frame, palette), act(frame, marked), next_bits


def received_pairs(p):
    code = received(p)
    return [m for i, m in enumerate(PAIR_MASKS) if code & (1 << i)]


def token_row(p):
    pairs = received_pairs(p)
    if len(pairs) > 3:
        raise ValueError(f"too many token slots for {p}")
    return sum(m << (6 * i) for i, m in enumerate(pairs))


def half_key(ty, p, frame, tokens):
    # A reversing frame exchanges the left and right faces.
    def face(side):
        i = side ^ (frame & 1)
        return act(frame, p[i]), (p.hot >> i) & 1

    return signature(ty, frame), face(0), face(1), tokens


def pipe_key(item):
    q, p = item
    own = half_key(q // 1024, p, 0, sum(1 << m for m in received_pairs(p)))
    back = ()
    if (c := p.continuation) is not None:
        other = pipe_systems()[c.target][c.back]
        back = half_key(c.target, other, c.frame, c.spent)
    return own, p.near, p.continuation is not None, back


def signed_tone(letter, near):
    """Combine bits of a signed letter into a four-bit key."""

    def bit(mask, i):
        return (mask >> i) & 1

    return (
        (bit(near, 1) ^ bit(near, 2)) << 3
        | (bit(letter, 4) ^ bit(near, 0)) << 2
        | (bit(letter, 2) ^ bit(letter, 5)) << 1
        | bit(letter, 0)
    )


def quiet_pipes(pipes):
    """Invert `Signed.tone` on quiet pipes of each type."""
    rows = {}
    for q, p in pipes.items():
        if p.continuation is not None or p.left != p.right:
            continue
        ty, letter = q // 1024, p.left
        near = p.near & letter if ty < 2 else 0
        tone = signed_tone(letter, near)
        k = 16 * ty + tone
        if k in rows:
            raise ValueError(f"tone {tone} is ambiguous for type {ty}")
        rows[k] = q
    return [rows.get(i, 0) for i in range(64)]


def orientation(q, spine):
    """Choose a stabilizing frame and a side where it takes q to a pivot."""
    ty, i = divmod(q, 1024)
    left, right, _ = spines()[spine]
    stabilizer = witnesses()["types"][ty]["stabilizer"]
    for frame, action in stabilizer:
        for side, pivot in enumerate((left, right)):
            if pivot == 1024 * ty + action[i]:
                return 2 * frame + side
    raise ValueError(f"pipe {q} cannot be oriented to spine {spine}")


def columns():
    pipes = indexed_pipes()
    ordered = [q for q, _ in sorted(pipes.items(), key=pipe_key)]
    orient = {q: orientation(q, c.spine) for q, p in pipes.items() if (c := p.continuation)}
    yield "token-slots", dense({q: token_row(p) for q, p in pipes.items()}), 18
    yield "pivot-orientation", dense(orient), 12
    yield "ordered-pipes", ordered, 12
    yield "pipe-ranks", dense({q: i for i, q in enumerate(ordered)}), 12
    yield "quiet-pipes", quiet_pipes(pipes), 12
