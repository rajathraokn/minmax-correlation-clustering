"""Exact finite checks for the LP, epochs and count. The Lean proofs are separate."""
from fractions import Fraction as R
from itertools import product


def optimizer_pairs():
    checked = ties = 0
    for m in range(1, 9):
        points = [R(j, 4*m) for j in range(4*m+1)]

        def grid(x):
            return max(2*R(i, m)*x - R(i, m)**2 for i in range(m+1))

        for x, y in product(points, repeat=2):
            if grid(x) <= min(grid(y), grid((x+y)/2)):
                assert (x-y)**2 <= 2*(grid(y)-grid(x)) + R(4, m*m)
                checked += 1
                ties += x > y
    assert ties
    return checked, ties


def stamps():
    count = 0
    for b in [1, 2, 99, 100, 101, 300, 1000, 100000]:
        for dx, dn, i in product(range(50), range(15), range(23)):
            start = R(i, 23) + R(600, b)
            end = start + R(dx, 39) + R(100*dn, b)
            assert int(start) <= int(end)
            assert int(end)-int(start) < 1+end-start
            if int(start) == int(end):
                assert dx < 39 and 100*dn < b
            count += 1
    return count


def envelopes():
    triples = [t for t in product(range(5), repeat=3) if 2*max(t) <= sum(t)]
    count = 0
    for k in range(4):
        for family in product(triples, repeat=k):
            m = tuple(max((v[j] for v in family), default=0) for j in range(3))
            assert 2*max(m) <= sum(m)
            count += 1
    return count


def precision():
    count = 0
    for L, Z, D, b in product(
        [1, 2, 4, 8, 16, 24, 64, 100], [1, 3, 7, 10**24, 2**512+1],
        [0, 1, 2, 15, 2**200], [1, 10, 101, 2**57]
    ):
        units = 10**5*L*Z
        m = 2*units*(2**L*(D+1))
        for d, n, z in product([0, D//2, D], [0, 1, 2, 10, 2**50],
                               [R(1, Z), R(2, Z), R(3, Z)]):
            delta = R(b*b, 10**10*L*L)*z**2
            assert R(1, units**2) <= delta
            assert 2**L*R(4*d, m*m) <= delta
            assert int(R(2*d, delta)+R(100*n, b)) < 2*D*units**2+100*n+1
            count += 1
    return count


def groups():
    count = 0
    for b, H, D in product([0, 1, 2, 3, 7], range(2, 18), range(1, 151)):
        def w(x):
            return x**(b+2)
        cost = sum((H+j)**b*w(D//(H+j)) for j in range(H))
        assert 2*cost <= w(D)
        assert 2*H*H**b*w(D//H) <= w(D)
        count += 2
    return count


def frames():
    def clog(x, base=2):
        j = 0
        while base**j < x:
            j += 1
        return j

    def cap(u, a, nu, j):
        shift = u-a*nu**j
        return 2**shift if shift >= 0 else 0

    count = 0
    for L, nu in product(range(1, 31), [2, 3, 4, 8, 31, 100]):
        h = clog(L+1)
        H = 2**h
        J = clog(2*L, nu)
        Z = 4*2**(24*(J+1))*4800*L*2**J
        units = 10**5*L*Z
        assert 2 <= H <= 2*L and J <= L and J+1 <= H and 2**J <= 4*L
        for u in range(h, h+L):
            M = 2**(u-h)
            for a in range(h, u+1):
                k = cap(u, a, nu, 0)
                for j in range(J+1):
                    s = cap(u, a, nu, j)
                    if s == 0:
                        break
                    K = cap(u, a, nu, j+1)
                    Q = 2**(a*nu**j)
                    b = max(1, (K+15)//16)
                    X = Q**(nu+150)
                    assert Q*s == H*M and s <= k <= M and Q >= H and K*Q <= s
                    assert units <= X and M <= b*X and 400*L*2**J <= X
                    assert Q*K*M <= k*M and Q*(s//H)*s <= k*M
                    for m in range(j, J+1):
                        if u > a*nu**m:
                            continue
                        if K:
                            assert j < m and u <= (a*nu**(j+1))*nu**(m-j-1)
                        if H <= s:
                            assert cap(h+u-a*nu**j, 2*h, nu, 0) == s//H
                    count += 1
    return count


def masks():
    """Enumerate both branches of the shared masked-cost slack."""
    count = 0
    for e, d, t, s in product((R(0), R(1, 128), R(1, 3)),
                              (R(0), R(1, 64), R(1, 2), R(2, 3), R(1)),
                              (R(0), R(3, 128), R(1, 2), R(1)),
                              (R(-1), R(0), R(1, 128), R(1, 2), R(1))):
        threshold = t-3*e if d <= 2*e else 0
        fee = max(0, t-3*e) if d <= 2*e else 0
        assert (s >= 0 and s >= threshold) == (s >= fee)
        count += 1
    return count


def endpoints():
    """Test zero and tight-row branches against arbitrary feasible points."""
    count = 0
    rows = list(product(map(R, range(-2, 3)), repeat=2))
    for f, g, v in product(rows, rows, map(R, range(-2, 3))):
        system = (f, g, (R(-2), -v))
        def good(x):
            return all(a+b*x <= 0 for a, b in system)

        choices = [R(0)] + [-a/b for a, b in system if b]
        feasible = [x*v for x in choices if good(x)]
        for t in (R(-10), R(-3, 2), R(0), R(1, 3), R(5)):
            if good(t):
                assert feasible and min(feasible) <= t*v
                count += 1
    return count


def price_grid():
    """Enumerate repeated and empty objective lists, including zero mesh index."""
    count = 0
    for size in range(5):
        for order in product(range(3), repeat=size):
            for m in range(5):
                x = [R(0), R(2, 3), R(1)]
                price = {}
                for i in order:
                    grid = [R(j, m) if m else R(0) for j in range(m+1)]
                    value = max(2*a*x[i]-a*a for a in grid)
                    assert 0 <= value <= x[i]**2
                    if m:
                        assert x[i]**2 <= value + R(1, m*m)
                    price[order.index(i)] = value
                assert len(price) == len(set(order))
                assert sum(price.values()) <= sum(x[i]**2 for i in set(order))
                count += 1
    return count


def plane_lp():
    """Compare affine substitutions with all intersections in a bounded box."""
    from itertools import combinations
    from random import Random

    rng = Random(20261220)
    count = empty = 0

    def root(a, b):
        return -a/b if b else R(0)

    for _ in range(250):
        p, q = (R(rng.randrange(-2, 3)) for _ in range(2))
        rows = [(-2, 1, 0), (-2, -1, 0), (-2, 0, 1), (-2, 0, -1)]
        rows += [tuple(rng.randrange(-3, 4) for _ in range(3)) for _ in range(4)]
        rows = [tuple(map(R, row)) for row in rows] + [(R(-8), -p, -q)]

        def price(points):
            return min((8+p*x+q*y for x, y in points
                        if all(a+b*x+c*y <= 0 for a, b, c in rows)), default=None)

        vertices = []
        for (a, b, c), (d, e, f) in combinations(rows, 2):
            det = b*f-e*c
            if det:
                vertices.append(((c*d-a*f)/det, (a*e-b*d)/det))

        pinned = []
        for a, b, c in rows + [(0, 0, 0)]:
            # After pinning x = u + v*y, every remaining row has one variable.
            u, v = root(a, b), root(c, b)
            for d, e, f in rows + [(0, 0, 0)]:
                y = root(d+e*u, f+e*v)
                pinned.append((u+v*y, y))
        opt = price(vertices)
        assert price(pinned) == opt
        count += 1
        empty += opt is None
    assert 0 < empty < count
    return count, empty


def compressed_history():
    """Keep simultaneous first crossings once, even if rows later recover."""
    count = 0
    for length in range(1, 7):
        for observations in product(range(4), repeat=length):
            def scan(seq):
                # Each digit encodes two binary row values. Compare with the
                # baseline at threshold 1/10000 in squared distance.
                flags, changes = 0, []
                for i, current in enumerate(seq):
                    new = flags | (current ^ seq[0])
                    if new != flags:
                        changes.append(i)
                    flags = new
                return flags, changes

            flags, changes = scan(observations)
            small = tuple(observations[i] for i in [0, *changes, length-1])
            assert small[0] == observations[0] and small[-1] == observations[-1]
            assert scan(small)[0] == flags
            assert len(small) <= flags.bit_count()+2
            count += 1
    return count


def encoding_limits():
    """Check dense coefficient and budget heights at extreme signs and ties."""
    from math import prod
    from random import Random

    rng = Random(37129)
    count = 0
    for n, k in product(range(7), range(11)):
        limit = 2**k
        def weight():
            d = rng.randrange(1, limit+1)
            return R(rng.randrange(0, d*limit+1), d)

        w = [[weight() for _ in range(2*n)] for _ in range(n)]
        den = prod(q.denominator for row in w for q in row)
        digits = n*n*(k+k)
        endpoint = n+k+digits+1
        high = max((sum(row)*den for row in w), default=R(0))
        assert high.denominator == 1
        assert den <= 2**digits and high <= 2**endpoint
        for row in w:
            x = sum((q if i % 2 else -q) for i, q in enumerate(row))
            bound = 2**(len(row)*(k+1))
            assert abs(x) <= bound and x.denominator <= bound
            assert abs(x.numerator) <= bound**2
        for j in (0, high//2, high.numerator):
            q = R(j, den)
            assert q.denominator <= 2**endpoint and abs(q) <= 2**endpoint
            count += 1
    return count


def descents():
    count = 0
    for parent in range(1, 200):
        for size in {0, 1, parent//2, parent-1, parent}:
            for h in range(2, 34):
                for nxt in {0, size//h}:
                    assert 2*nxt <= parent and nxt < parent
                    assert 2*(size//h) <= parent and size//h < parent
                    for y in {0, size//h, size//h+1}:
                        assert (h*y <= size) == (y <= size//h)
                    count += 1
    return count


def path_commit():
    """Only keep the failed path. Check order, halving and prefix closure."""
    from random import Random
    rng = Random(365)
    count = 0
    for k in range(1, 65):
        def children(a):
            p = k >> len(a)
            return [a+(i,) for i in range(2)] if p >= 2 else []
        def unfold(a):
            return [a] + [v for u in children(a) for v in unfold(u)]
        order = unfold(())
        for _ in range(15):
            faults = {a for a in order if not rng.randrange(8)}
            seen = []
            def lookup(a, fuel):
                assert k >> len(a) <= fuel
                seen.append(a)
                if a in faults:
                    return a
                for c in children(a):
                    fail = lookup(c, fuel-1)
                    if fail is not None:
                        return fail
                return None
            first = lookup((), k)
            assert first == next((a for a in order if a in faults), None)
            assert seen == order[:len(seen)]
            if first is not None:
                saved = {first[:i] for i in range(len(first)+1)}
                assert saved.issubset(seen)
                assert all(a[:-1] in saved for a in saved)
            else:
                assert seen == order
            count += 1
    return count


def supplier_epochs():
    """Reconstruct both epoch suffixes and the local failure exclusion."""
    from itertools import combinations_with_replacement
    count = resets = 0
    for length in range(1, 8):
        for labels in combinations_with_replacement(range(6), length):
            start = 0
            for n, label in enumerate(labels):
                if n and label != labels[n-1]:
                    start = n
                    resets += 1
                pos = min(i for i in range(n+1) if labels[i] == label)
                assert pos == start and pos + (n-pos) == n
                assert labels[pos:] == labels[start:]
                assert labels[pos] - labels[0] == labels[n] - labels[0]
                # Joint epochs rerun only inside the current old epoch.
                for t in (1, 2, 4):
                    inner = [(i-start)//t for i in range(start, n+1)]
                    k = inner.index(inner[-1])
                    assert start+k <= n and n-(start+k) < t
                    assert inner[k:] == [inner[-1]]*(len(inner)-k)
                    count += 1
    assert resets
    return count, resets


def uniform_mesh():
    """Check one resolution for all supplier dimensions and both tolerances."""
    count = 0
    for n in [1, 2, 3, 5, 15, 16, 17, 127, 128, 129, 10**6]:
        L = (2*n-1).bit_length()
        D = (2**L)**4
        for e in [1, 2, 4, 10]:
            J = ((2*L-1).bit_length()+e-1)//e
            P = 400*L*2**J
            Z = 4*(2**24)**(J+1)*(12*P)
            m = 2*(10**5*L*Z)*(2**L*(D+1))
            for y in {0, 1, n//2, n}:
                for q in {0, 1, y*y}:
                    for d in {y*q*y, n*n, D}:
                        assert d <= D
                        err = R(4*d, m*m)
                        for b in {1, max(1, y//16)}:
                            for width in {R(1, Z), R(1, 12*P), R(1, 2*(2**24)**(J+1))}:
                                allowance = b*b*width**2/(10**10*L*L)
                                assert 2**L*err <= allowance
                                assert allowance + err < b*b*width**2/10000
                                assert allowance <= 2*max(1,y)**2
                                count += 1
    return count


def supplier_log():
    """The latest window, followed by any number of old calls, owns the forest."""
    from random import Random
    rng = Random(859)
    checks = 0
    for slots in [1, 2, 5, 400, 1600]:
        def supplier(route):
            for i, (level, outer, _, branch) in enumerate(route):
                if branch:
                    return (route[i+1:], level, outer, (branch-1)//slots)
            return None
        routes = [()]
        owners = {(): None}
        events, history = [], [{}]
        for time in range(1, 97):
            parent = rng.choice(routes)
            j, old, joint = (rng.randrange(10) for _ in range(3))
            if rng.randrange(3):
                q = rng.randrange(60)
                slot = rng.randrange(slots)
                branch = 1 + q*slots + slot
                key = (parent, j, old, q)
                for inner in [joint, joint+1]:
                    for w in [0, slots-1]:
                        assert supplier(((j,old,inner,1+q*slots+w),)+parent) == key
                        checks += 1
            else:
                branch, key = 0, owners[parent]
            route = ((j,old,joint,branch),)+parent
            assert key == supplier(route)
            routes.append(route)
            owners[route] = key
            events.insert(0,(key,time))
            history.append({**history[-1], key:time})
            for t in [0, time, time-1, rng.randrange(time+1)]:
                for k in [None,key,rng.choice(list(owners.values()))]:
                    got = next((v for a,v in events[time-t:] if a == k),0)
                    assert got == history[t].get(k,0)
                    checks += 1
    return checks


def child_replay():
    """Joint time zero can be much later than the old marking baseline."""
    from random import Random
    rng = Random(902)
    checks = 0
    for n in range(0, 25):
        for first in range(n+1):
            for second in range(n-first+1):
                universe = range(16)
                arrives = {u:rng.randrange(n+1) for u in universe}
                sets = [{u for u in universe if arrives[u] <= k} for k in range(n+1)]
                original = sets[first]
                oldHits = [set(rng.sample(sorted(original),rng.randrange(len(original)+1)))
                           for _ in range(n-first+1)]
                newHits = [set(rng.sample(sorted(original),rng.randrange(len(original)+1)))
                           for _ in range(n-first-second+1)]
                costly, pad = set(list(original)[::3]), set(list(original)[1::2])
                old, window = set(), set()
                for i in range(n-first-second+1):
                    t = first+second+i
                    hits = set.union(*oldHits[:second+i+1]) | set.union(*newHits[:i+1])
                    exceptions = (sets[t]-original) | hits | costly
                    assert old <= exceptions <= sets[t]
                    assert window <= pad | exceptions <= sets[t]
                    old, window = exceptions & sets[t], pad | exceptions
                    checks += 1
                assert t == n
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    for test in (optimizer_pairs, stamps, envelopes, precision, groups, frames,
                 masks, endpoints, price_grid, plane_lp, compressed_history, encoding_limits,
                 descents, path_commit, supplier_epochs, uniform_mesh, supplier_log, child_replay):
        print(test.__name__, test())
