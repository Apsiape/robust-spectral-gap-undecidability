"""Independent decoder and termination-certificate checker for table.run.json.

This file reads data only. Structural checks apply to every M. The bounded
executions are additional diagnostics and are never used as a cutoff for M.
"""
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

raw = Path("table.run.json").read_bytes()
data = json.loads(raw)
units, graphs, rom = data["unit"], data["graphs"], data["register_machine"]
box, banks = data["box"], data["banks"]
checks = Counter()


def prove_kernel(name, rows):
    op, d = name.split(":")
    d = int(d)
    small = {"ID": ("J", 0), "UP": ("a", 1), "DOWN": ("a", -1),
             "BDEC": ("b", -1), "AZ": ("Z", 0), "BZ": ("W", 0)}
    if op in small:
        assert rows == [[*small[op], "+", "-"]] and d == 0
        return
    assert d > 0 and op in ("MUL", "DIV", "FLOOR")
    # Parse maximal straight paths, validating both branches in each row.
    # The first loop trades one a for d b, or d a for one b. The other
    # loops only decrease b. An arbitrary position reaches a loop or exits.
    assert rows[:2] == [["W", 0, 1, "!"], ["Z", 0, "!", 2]]
    assert len(rows) == (d+5 if op == "FLOOR" else 3*d+5+int(op == "MUL"))
    stop = d+3
    for position in range(2, stop):
        offset = position-2
        if op == "MUL":
            axis, delta = ("a", -1) if offset == 0 else ("b", 1)
            block = stop if offset == 0 else stop+2+d-offset
        else:
            axis, delta = ("b", 1) if offset == d else ("a", -1)
            block = "!" if offset == d else stop
            if op == "DIV" and 0 < offset < d:
                block = stop+2+d-1-offset
        successor = 2 if position == stop-1 else position+1
        assert rows[position] == [axis, delta, successor, block], (name, position)
    assert rows[stop:stop+2] == [["b", -1, stop+1, "+"], ["a", 1, stop, "!"]]
    if op == "FLOOR":
        return
    # Overflow undo and remainder restoration have no back edge to TAKE.
    rollback = 2*d+5 if op == "MUL" else 2*d+4
    for pos in range(stop+2, rollback):
        axis, delta = ("b", -1) if op == "MUL" and pos+1 < rollback else ("a", 1)
        assert rows[pos] == [axis, delta, pos+1, "!"], (name, pos)
    for pos in range(rollback, len(rows)):
        consume = pos < rollback + (d if op == "MUL" else 1)
        dest = pos+1 if pos+1 < len(rows) else rollback
        expected = ["b" if consume else "a", -1 if consume else 1, dest,
                    "-" if pos == rollback else "!"]
        assert rows[pos] == expected, (name, pos, rows[pos], expected)


def execute_unit(name, a, b, limit, start=0):
    pc = start
    steps = 0
    while isinstance(pc, int):
        steps += 1
        assert steps < 12*(limit+2) + 4*len(units[name])
        action, sign, go, fail = units[name][pc]
        if action == "a":
            if 0 <= a+sign <= limit:
                a += sign
                pc = go
            else:
                pc = fail
        elif action == "b":
            if 0 <= b+sign <= limit:
                b += sign
                pc = go
            else:
                pc = fail
        else:
            value = {"J": 0, "Z": a, "W": b}[action]
            pc = fail if value else go
    return pc, a, b


def execute_graph(name, bound, a, b=0, unit=False):
    pc = 0
    for _ in range(100000):
        if isinstance(pc, str):
            return pc, a
        op, arg, ok, other = graphs[name]["rows"][pc]
        if unit:
            result, a, b = execute_unit(f"{op}:{arg}", a, b, bound)
            pc = {"+": ok, "-": other, "!": "N"}[result]
            continue
        if op in ("MUL", "DIV", "FLOOR") and (a == 0 or b):
            return "N", a
        if op == "MUL":
            success = a*arg <= bound
            if success:
                a *= arg
        elif op in ("DIV", "FLOOR"):
            success = op == "FLOOR" or a % arg == 0
            if success:
                a //= arg
        elif op in ("UP", "DOWN"):
            delta = 1 if op == "UP" else -1
            success = 0 <= a+delta <= bound
            if success:
                a += delta
        elif op == "BDEC":
            success = b > 0
            b -= int(success)
        else:
            assert op == "ID"
            success = True
        pc = ok if success else other
    raise AssertionError("unexpected long diagnostic trajectory")


def verify_machine(graph, distance):
    # Recover the simulation boundaries from code lengths and match every
    # physical transition to its abstract instruction. Every successful
    # return between boundaries grows a by at least clock / max_prime > 1.
    pc, prime = rom["code"], rom["primes"]
    offsets = [0]
    for op, x, yes, no in pc:
        assert op in ("I", "D", "J", "H")
        offsets.append(offsets[-1] + {"I": 2, "D": 3, "J": 1, "H": 1}[op])
        if op != "H":
            assert 0 <= yes < len(pc)
        if op == "D":
            assert 0 <= no < len(pc)
    rows = graph["rows"]
    clock = rom["clock"]
    assert max(prime.values()) < clock
    for index, (op, x, yes, no) in enumerate(pc):
        s = offsets[index]
        step = rows[s:offsets[index+1]]
        if op == "H":
            assert step == [["ID", 0, offsets[-1], "N"]]
            continue
        clock_step = ["MUL", clock, offsets[yes], "N"]
        if op == "I":
            assert step == [["MUL", prime[x], s+1, "N"], clock_step]
        elif op == "D":
            assert step == [["DIV", prime[x], s+1, s+2], clock_step,
                            ["MUL", clock, offsets[no], "N"]]
        else:
            assert step == [clock_step]
        checks["clocked_steps"] += 1
    s = offsets[-1]
    used = set()
    while rows[s][0] == "DIV" and rows[s][2] == s:
        op, p, yes, no = rows[s]
        assert p > 1 and p not in used and no == s+1
        used.add(p)
        s += 1
    assert used == (set(prime.values()) | {clock}) - {2, 19}
    assert rows[s:s+2] == [["DIV", 19, s+1, s+2], ["MUL", 1 if distance else 2, s, "N"]]
    s += 2
    for _ in range(distance):
        assert rows[s] == ["DOWN", 0, s+1, "N"]
        s += 1
    if not distance:
        assert rows[s:] == [["ID", 0, "Y", "N"]]
    else:
        q = 5 if distance == 1 else 7
        r = 12-q
        # Each exchange decreases just the indicated valuation.
        assert math.gcd(q, r) == math.gcd(2*q, r) == 1
        assert rows[s:] == [["DIV", q, s+1, s+2], ["MUL", r, s, "N"],
                            ["DIV", r, s+3, "Y"], ["MUL", 2*q, s+2, "N"]]


def verify_counter_test(rows, base, multiplier, result):
    # Successful saturation calls grow. Strip calls shrink. Each ordinary
    # return restores its positive input. Check every branch by offset.
    count = 2*multiplier
    s = base+2
    assert rows[base:s] == [["MUL", 22, base+1, "N"], ["UP", 0, s, "N"]]
    for i in range(count):
        assert rows[s+i] == ["MUL", 11, s+(i+1) % count,
                            s+count+3*int(i >= multiplier)]
    for parity in (0, 1):
        j = s+count+3*parity
        assert rows[j:j+3] == [["DIV", 11, j, j+1], ["DOWN", 0, j+2, "N"],
                               ["DIV", 22, result[parity], "N"]]
    return s+count+6


def prove_front_end():
    plain = graphs["count"]["rows"]
    assert verify_counter_test(plain, 0, 16, ["N", "Y"]) == len(plain)
    rows = graphs["bin"]["rows"]
    assert rows[:2] == [["MUL", 22, 1, "N"], ["UP", 0, 2, "N"]]
    for pos in range(2, 18):
        assert rows[pos] == ["MUL", 11, 2+(pos-1) % 16, 35-pos]
    for pos in range(18, 49):
        assert rows[pos] == ["DIV", 11, pos+1, 50 if pos == 33 else "N"]
    assert rows[49:51] == [["MUL", 2, 33, "N"], ["DIV", 2, 51, 66]]
    for pos in range(51, 66):
        assert rows[pos] == ["MUL", 11, pos+1 if pos < 65 else 50, "N"]
    assert rows[66:68] == [["DOWN", 0, 67, "N"], ["FLOOR", 22, 68, "N"]]
    # Scan: exact restored count at u, increment once, exact restored
    # count at u+1. The only cycle advances by one on both parity branches.
    mid = verify_counter_test(rows, 68, 1, [78, 89])
    assert mid == 78 and rows[78] == ["UP", 0, 79, "N"]
    assert verify_counter_test(rows, 79, 1, [68, 100]) == 89
    assert rows[89] == ["UP", 0, 90, "N"]
    assert verify_counter_test(rows, 90, 1, [100, 68]) == 100
    assert rows[100:] == [["DOWN", 0, "Y", "N"]]
    assert graphs["direct"]["rows"] == [["ID", 0, "Y", "N"]]
    assert graphs["take_y"]["rows"] == [["BDEC", 0, 0, "Y"]]
    for j in range(3):
        move = graphs[f"move{j}"]["rows"]
        assert move[0] == ["MUL", 22, 1, "N"]
        assert move[1:-1] == [["UP", 0, i+1, "N"] for i in range(1, j+2)]
        assert move[-1] == ["MUL", 7, j+2, "Y"]
        for direction, sign in (("plus", "UP"), ("minus", "DOWN")):
            walk = graphs[direction+str(j)]["rows"]
            assert len(walk) == j+1 and walk[0] == ["BDEC", 0, int(j > 0), "Y"]
            assert all(walk[i] == [sign, 0, (i+1) % (j+1), "N"] for i in range(1, j+1))


def run_header_checks():
    for name, rows in units.items():
        prove_kernel(name, rows)
        checks["unit_rows"] += len(rows)
        op, factor = name.split(":")
        d = int(factor)
        if op not in ("DIV", "MUL", "FLOOR"):
            continue
        for bound in (3, d+1, 2*d+5):
            for a in {1, 2, bound, max(1, bound//d), min(d, bound)}:
                want = ("+", a*d, 0) if a*d <= bound else ("-", a, 0)
                if op != "MUL":
                    want = ("+", a//d, 0) if op == "FLOOR" or a % d == 0 else ("-", a, 0)
                assert execute_unit(name, a, 0, bound) == want
                checks["primitive_examples"] += 1
        for start in range(len(rows)):
            for a, b in ((0, 0), (1, 3), (3, 2)):
                execute_unit(name, a, b, 3, start)
                checks["injected_trajectories"] += 1
    for graph in graphs.values():
        assert graph["roles"] == 2 + sum(len(units[f"{op}:{n}"]) for op, n, *_ in graph["rows"])
        for op, d, yes, no in graph["rows"]:
            for dest in (yes, no):
                assert dest in ("Y", "N") or 0 <= dest < len(graph["rows"])
    assert len(graphs) == 16
    prove_front_end()
    for j in range(3):
        verify_machine(graphs[f"job{j}"], j)
    for name in graphs:
        for bound in (3, 8, 33):
            for a, b in itertools.product(range(bound+1), repeat=2):
                ans = execute_graph(name, bound, a, b, True)
                assert ans == execute_graph(name, bound, a, b, False)
                checks["complete_trajectories"] += 1



def parse_rom():
    """Decode every ROM block as structured loops, without executing it.

    A loop is recognized from its backwards edge and the empty branch of
    its header. The decoder has no assembler, labels for local branches,
    or knowledge of the emitted lengths of the structured loops.
    """
    starts, src, code = rom["entry"], rom["source"], rom["code"]
    assert len(starts) == len(src) and starts[0] == 0
    assert all(0 <= n < len(src) for n in rom["labels"].values())
    assert rom["clock"] == 251
    # Each conditional edge can be checked while its block is parsed.
    def decode(lo, end):
        result = []
        while lo < end:
            op, x, y, n = code[lo]
            if (op == "D" and isinstance(n, int) and lo+2 <= n <= end
                    and code[n-1] == ["J", 0, lo, "N"]
                    and all(lo < row[3] < n for row in code[lo+1:n-1] if row[0] == "D")):
                assert y == lo+1
                result.append(("loop", x, tuple(decode(lo+1, n-1))))
                lo = n
            elif op == "I":
                assert y == lo+1 and n == "N"
                result.append(("+", x))
                lo += 1
            elif op == "D" and n == y == lo+1:
                result.append(("-", x))
                lo += 1
            else:
                result.append(("branch", lo, op, x, y, n))
                lo += 1
        return result

    def clear(x):
        return ("loop", x, ())

    def transfer(x, y):
        return ("loop", x, (("+", y),))

    def copy(x, y):
        assert len({x, y, "$H"}) == 3
        return [clear(y), ("loop", x, (("+", y), ("+", "$H"))), transfer("$H", x)]

    def times(x, y, z):
        assert len({x, y, z, "$G", "$H"}) == 5
        return [clear(z), ("loop", x, tuple(copy(y, "$G") + [transfer("$G", z)]))]

    for index, (op, *args) in enumerate(src):
        start = starts[index]
        end = starts[index+1] if index+1 < len(src) else len(code)
        assert start < end <= len(code)
        block = decode(start, end)
        if op == "HALT":
            assert block == [("branch", start, "H", 0, "Y", "N")]
        elif op in ["JMP", "JZ"]:
            dest = starts[rom["labels"][args[-1]]]
            if op == "JMP":
                assert block == [("branch", start, "J", 0, dest, "N")]
            else:
                assert block == [("branch", start, "D", args[0], start+1, dest), ("+", args[0])]
        elif op == "SET":
            assert block == [clear(args[0])] + [("+", args[0])]*int(args[1])
        else:
            prefix = copy(args[1], "$A")
            if op != "COPY":
                prefix += copy(args[2], "$B")
            assert block[:len(prefix)] == prefix
            out = {"MUL": "$C", "POW": "$C", "DIV": "$C"}.get(op, "$A")
            assert block[-2:] == [clear(args[0]), transfer(out, args[0])]
            body = block[len(prefix):-2]
            if op == "COPY":
                assert not body
            elif op == "ADD":
                assert body == [transfer("$B", "$A")]
            elif op == "SUB":
                assert body == [("loop", "$B", (("-", "$A"),))]
            elif op == "MUL":
                assert body == times("$A", "$B", "$C")
            elif op == "POW":
                power = times("$C", "$A", "$D") + [transfer("$D", "$C")]
                assert body == [clear("$C"), ("+", "$C"), ("loop", "$B", tuple(power))]
            else:
                assert op in ("DIV", "MOD")
                begin = [clear("$C")] + copy("$B", "$D") + [clear("$E")]
                assert body[:5] == begin and len(body) == 12
                j = body[5][1]
                # The quotient loop rolls back exactly the failed prefix.
                # Its backwards edge goes to the copy following clear C.
                outer = body[10][4]
                assert decode(start, outer) == prefix + [clear("$C")]
                assert body[5:] == [
                    ("branch", j, "D", "$D", j+1, j+4),
                    ("branch", j+1, "D", "$A", j+2, j+6),
                    ("+", "$E"), ("branch", j+3, "J", 0, j, "N"),
                    ("+", "$C"), ("branch", j+5, "J", 0, outer, "N"),
                    transfer("$E", "$A")]
        checks["parsed_source_blocks"] += 1
        checks["parsed_instructions"] += end-start
    assert checks["parsed_instructions"] == len(code)


def run_register_checks():
    # Compare each source instruction with its actual microcode in isolation.
    prime = rom["primes"]
    assert len(prime.values()) == len(set(prime.values()))
    assert prime["in"] == 7 and prime["ell"] == 19 and prime["T"] == 2
    for p in list(prime.values())+[rom["clock"]]:
        assert p > 1 and all(p % d for d in range(2, math.isqrt(p)+1))
    starts, code, labels = rom["entry"], rom["code"], rom["labels"]
    assert starts[0] == 0 and len(starts) == len(rom["source"])
    assert sorted(set(starts)) == starts
    assert all(not var.startswith("$") for row in rom["source"] for var in row)
    for i, (op, *args) in enumerate(rom["source"]):
        for values in ((0, 0), (1, 2), (5, 3), (2, 1), (4, 0)):
            regs = {x: (0 if x.startswith("$") else 3) for x in prime}
            for pos, var in enumerate(args[1:]):
                if var in regs:
                    regs[var] = values[pos]
            if op == "JZ":
                regs[args[0]] = values[0]
            if op in ("DIV", "MOD") and not regs[args[2]]:
                continue
            for name in ("$A", "$B", "$C", "$D", "$E", "$F", "$G"):
                regs[name] = 2
            target = {x: v for x, v in regs.items() if not x.startswith("$")}
            next_line = i+1
            if op == "HALT":
                next_line = "halt"
            elif op == "JMP":
                next_line = labels[args[0]]
            elif op == "JZ":
                if not regs[args[0]]:
                    next_line = labels[args[1]]
            elif op == "SET":
                target[args[0]] = int(args[1])
            elif op == "COPY":
                target[args[0]] = regs[args[1]]
            else:
                a, b = regs[args[1]], regs[args[2]]
                target[args[0]] = {"ADD": lambda: a+b, "SUB": lambda: max(0, a-b),
                                    "MUL": lambda: a*b, "DIV": lambda: a//b,
                                    "MOD": lambda: a % b, "POW": lambda: a**b}[op]()
            low = starts[i]
            hi = starts[i+1] if i+1 < len(starts) else len(code)
            cursor = low
            for _ in range(100000):
                if cursor == "halt" or not low <= cursor < hi:
                    break
                inst, r, y, n = code[cursor]
                if inst == "H":
                    cursor = "halt"
                elif inst == "J":
                    cursor = y
                elif inst == "I":
                    regs[r] += 1
                    cursor = y
                elif regs[r]:
                    regs[r] -= 1
                    cursor = y
                else:
                    cursor = n
            assert cursor == ("halt" if next_line == "halt" else starts[next_line])
            assert all(regs[x] == value for x, value in target.items()) and not regs["$H"]
            checks["register_blocks"] += 1


def verify_banks():
    names = ["count", "bin", "move0", "move1", "move2", "up0", "up1", "up2",
             "ordinate", "turn", "seed", "job0", "job1", "job2", "down0",
             "down1", "down2", "far0", "far1"]
    assert [b["name"] for b in banks] == names
    assert [b["tier"] for b in banks] == [0, 1, 2, 2, 2, 3, 3, 3, 4, 5, 6, 7, 7, 7, 8, 8, 8, 9, 10]
    domains = ["+0M", "+0M"] + ["+0M"]*3 + ["**M"]*4 + ["0*M", "*0M"]
    domains += ["+00"]*3 + ["**0"]*3 + ["*00"]*2
    sources = ["1", "count count@x+1"] + ["bin"]*3 + ["rear_point"]*4
    sources += ["ordinate", "turn"] + ["seed"]*3 + ["front_point"]*3 + ["job0", "far0"]
    rules = ["count", "bin", "move0", "move1", "move2", "plus0", "plus1", "plus2",
             "take_y", "plus1", "direct", "job0", "job1", "job2", "minus0", "minus1",
             "minus2", "direct", "direct"]
    point_tiers = {"rear_point": 3, "front_point": 8}
    tier = {b["name"]: b["tier"] for b in banks} | point_tiers
    required = {"L": 1, "rear_point": 1, "front_point": 1, "charge": 1, "carrierX": 1,
                "carrierZ": 1, "x-link": 1, "y-link": 7, "z-link": 7}
    terms = box["terms"]
    for i, bank in enumerate(banks):
        name = names[i]
        assert bank["xor"] == sources[i].split()
        assert bank["source_domain"] == domains[i] and bank["graph"] == rules[i]
        assert bank["abc"] == {8: "yxz", 18: "xZy"}.get(i, "xyz")
        assert bank["yes_face"] == ("0" if 10 <= i <= 16 else "M")
        expected = None
        if 5 <= i <= 7 or 14 <= i <= 16:
            expected = names[i-3]
        assert bank["compare"] == expected
        assert bank["no_face"] == (None if expected else "M")
        for token in bank["xor"]:
            identity = token.split("@")[0]
            if identity in tier and identity not in point_tiers:
                assert tier[identity] < bank["tier"]
        r = graphs[rules[i]]["roles"]
        required.update({f"{name}.H": 2*r, f"{name}.V": r, f"{name}.Y": 1, f"{name}.N": 1})
        rows = [(op, target[1], price, cond) for op, target, price, cond in terms
                if isinstance(target, list) and target[0] == name]
        price = (65536**(10-tier[name])) * (16 if expected else 1)
        assert set(rows) == {("PIN_SLOT", "H,V", price, "inactive"),
                             ("PIN_STOP", "Y,N", price, "unauthorized"),
                             ("STAR2", "role", price, "enabled"),
                             ("SQUARE2", "H", price, "all four edges")}
        assert len(rows) == 4
    assert box["site"] == required
    assert len(required) == 9+4*len(banks)
    assert sum(required.values()) == box["qubits"] < 2**26
    assert box["side"] == 65 and box["radius"] == 32
    assert box["h"] == 64 and box["ell0"] == 32 and box["order"] == 1048576
    assert box["charge_flags"] == ["A:job0", "A:front_point", "z=M:far0", "z=M:far1"]
    assert box["normalization"] == "2^-8192/u"
    assert len(terms) == 3+4*19+4+9+6
    for item, index in point_tiers.items():
        assert [row[2] for row in terms if row[1] == item] == [65536**(10-index), 16*65536**(10-index)]
    assert terms[:3] == [["L_PAD", "L", 2**4096, "every offset"],
                         ["L_CENTER", "L", -(65**3+1)*2**4096, "true"],
                         ["PIN_GHOST", "all except L", 1, "every offset with L=0"]]
    assert {row[0] for row in terms[-15:-7]} == {"PIN_LINK", "FRAME_PIN", "FLAT2", "FLAT128",
                                                  "STAR64", "STAR_SWAP", "PIN_MATTER", "PRICE"}
    assert [row[2] for row in terms[-6:]] == ["-t", "-t", "t"]*2
    assert terms[-7][0] == "CORNER0"
    assert box["J"] == "2^(2^h)" and box["t"] == "2^-J"
    assert box["frame"] == {"A": "z=0", "B": "z=M or (x=y=0 and z>0)"}
    assert box["group"] == {"normal_form": "(-1)^s X^a Z^b", "bits": ["s","a","b"],
                            "cocycle": "b_left*a_right", "permutation": [1,0],
                            "characters": {"X": "b", "Z": "a"}}
    for k, (name, level, face) in enumerate([("rear_point", 3, "z=M"), ("front_point", 8, "z=0")]):
        cost = 1 << (160 - 16*level)
        assert terms[79+2*k:81+2*k] == [["PRICE", name, cost, face],
                                        ["PIN_POINT", name, 16*cost, "off "+face]]
    assert terms[83:92] == [
        ["PIN_LINK","xyz",1,"inactive"], ["FRAME_PIN","xyz",1,"within A or within B"],
        ["FLAT2",["xy","xz","yz"],1,"all four edges"], ["FLAT128","yz",1,"all four edges"],
        ["STAR64","D*D",1,"enabled"], ["STAR_SWAP","binary",1,"outside A and B"],
        ["PIN_MATTER","charge",1,"unmarked"], ["PRICE",["carrierX","carrierZ"],1,"enabled"],
        ["CORNER0","z-link","q","x=y=z=0, active, pinned endpoints"]]
    for idx, kind in enumerate(["X","Z"]):
        assert terms[92+3*idx:95+3*idx] == [
            ["TRANSMIT",kind,"-t","active y bond on A, frame link zero"],
            ["END",kind,"-t","A and job0"], ["END",kind,"t","A and front_point"]]
    assert sum(1 for term in terms if term[0] == "STAR2") == len(banks)
    return {"qubits": sum(required.values()), "banks": len(names), "slots": len(required)}


if __name__ == "__main__":
    assert __debug__, "checker requires assertions"
    run_header_checks()
    parse_rom()
    run_register_checks()
    inventory = verify_banks()
    report = {"table_sha256": hashlib.sha256(raw).hexdigest(), "verified": True,
              "inventory": inventory, "checks": dict(checks),
              "all_size_certificates": ["unit loop ranks", "clock domination", "restoring scan",
                                        "valuation descent", "projection drains", "DAG tiers",
                                        "structured ROM decomposition"]}
    Path("check_table.run.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report))

