"""Generate the finite role graph and factored box operator in table.run.json.

Unit rows are [axis, signed step, success, face]. Tests Z and W test a=0
and b=0, respectively. A jump has step zero. A local row index belongs to
its macro PC. + and - are the two continuations and ! is the fault drain.
The JSON stores shared row templates, not one copy per invocation.
"""
from collections import Counter
from pathlib import Path
import json

H, L0 = 64, 32
CLOCK = 251
# The first three names are the input, output and auxiliary valuation.
NAMES = ("in T ell one two three four five seven eleven hundred thousand "
         "target power i j J remain k total optional lower prev mod5 mod7 "
         "r5 r7 tmp tmp2 tmp3 code pc tape instr op arg a b c u v w").split()
PRIMES = [7, 2, 19, 3, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
          67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
          139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
          223, 227, 229, 233, 239, 241]
REG = dict(zip(NAMES + ["$A", "$B", "$C", "$D", "$E", "$F", "$G", "$H"], PRIMES))
assert "$H" in REG

# Nonnegative registers. SUB saturates at zero. DIV and MOD use a positive
# divisor. JZ branches on zero. All other arithmetic uses captured inputs.
PROGRAM = f"""
SET one 1
SET two 2
SET three 3
SET four 4
SET five 5
SET seven 7
SET eleven 11
SET hundred 100
SET thousand 1000
POW target seven in
SET power 1
SET i 0
find:
MUL power power eleven
ADD i i one
SUB tmp target power
JZ tmp found
JMP find
found:
SET j {H}
POW j two j
POW J two j
SET ell {L0}
SET prev 0
newlength:
POW k two ell
MUL tmp J three
DIV tmp tmp four
MUL tmp tmp k
POW total two tmp
ADD remain total one
SET optional 0
POW mod5 five ell
MUL mod5 mod5 four
DIV r5 mod5 five
POW mod7 seven ell
MUL mod7 mod7 three
DIV r7 mod7 seven
ADD r7 r7 one
nextstation:
MUL lower thousand k
ADD tmp prev hundred
SUB tmp2 tmp lower
ADD lower lower tmp2
COPY T r5
increase:
SUB tmp T lower
JZ tmp advance
MOD tmp T mod7
SUB tmp2 tmp r7
SUB tmp3 r7 tmp
ADD tmp2 tmp2 tmp3
JZ tmp2 accepted
advance:
ADD T T mod5
JMP increase
accepted:
COPY prev T
SUB i i one
SUB remain remain one
JZ i selected
JZ remain longer
JMP nextstation
longer:
ADD ell ell one
JMP newlength
selected:
JZ remain interpret
HALT
interpret:
SET tmp {L0}
SUB code ell tmp
SET pc 0
SET a 0
SET b 0
fetch:
COPY tape code
COPY c pc
scan:
JZ tape done
SET instr 0
peel:
MOD tmp tape two
JZ tmp even
DIV tape tape two
JZ c decode
SUB c c one
JMP scan
even:
DIV tape tape two
ADD instr instr one
JMP peel
decode:
JZ instr done
SUB instr instr one
MOD op instr four
DIV arg instr four
JZ op incA
SUB op op one
JZ op incB
SUB op op one
ADD arg arg one
SET u 0
targets:
MOD tmp arg two
JZ tmp more
DIV v arg two
JZ op decA
JZ b zero
SUB b b one
COPY pc v
JMP fetch
decA:
JZ a zero
SUB a a one
COPY pc v
JMP fetch
zero:
COPY pc u
JMP fetch
more:
DIV arg arg two
ADD u u one
JMP targets
incA:
ADD a a one
COPY pc arg
JMP fetch
incB:
ADD b b one
COPY pc arg
JMP fetch
done:
HALT
"""


class Assembler:
    def __init__(self):
        self.labels = {}
        self.rows = []

    def label(self, name):
        assert name not in self.labels
        self.labels[name] = len(self.rows)

    def emit(self, op, arg=0, yes=None, no="N"):
        if yes is None:
            yes = len(self.rows) + 1
        self.rows.append([op, arg, yes, no])

    def resolve(self):
        def address(x):
            if isinstance(x, str) and x not in ("N", "Y", "+", "-", "!"):
                return self.labels[x]
            return x
        return [[op, val, address(y), address(n)] for op, val, y, n in self.rows]


def compile_registers():
    graph = Assembler()
    program = []
    labels = {}
    for line in PROGRAM.splitlines():
        if line.endswith(":"):
            labels[line[:-1]] = len(program)
        elif line:
            program.append(line.split())
    serial = 0

    def unique():
        nonlocal serial
        serial += 1
        return f"U{serial}"

    def jump(dst):
        graph.emit("J", 0, dst)

    def inc(reg):
        graph.emit("I", reg)

    def take(reg, empty):
        graph.emit("D", reg, no=empty)

    def repeat(reg, body):
        head, end = unique(), unique()
        graph.label(head)
        take(reg, end)
        body()
        jump(head)
        graph.label(end)

    def clear(reg):
        repeat(reg, lambda: None)

    def move(src, dst):
        repeat(src, lambda: inc(dst))

    def clone(src, dst):
        # $H is zero between calls, even when src itself is a temporary.
        clear(dst)
        repeat(src, lambda: (inc(dst), inc("$H")))
        move("$H", src)

    def add_copy(src, dst):
        clone(src, "$G")
        move("$G", dst)

    def product(left, right, dst):
        clear(dst)
        repeat(left, lambda: add_copy(right, dst))

    def quotient(remainder):
        # A holds the remainder, B the divisor, C the quotient.
        head, inner, fits, stop = unique(), unique(), unique(), unique()
        clear("$C")
        graph.label(head)
        clone("$B", "$D")
        clear("$E")
        graph.label(inner)
        take("$D", fits)
        take("$A", stop)
        inc("$E")
        jump(inner)
        graph.label(fits)
        inc("$C")
        jump(head)
        graph.label(stop)
        move("$E", "$A")
        return "$A" if remainder else "$C"

    entries = []
    for line, instruction in enumerate(program):
        entries.append(len(graph.rows))
        graph.label(f"L{line}")
        op, *args = instruction
        if op == "JMP":
            jump(f"L{labels[args[0]]}")
            continue
        if op == "JZ":
            take(args[0], f"L{labels[args[1]]}")
            inc(args[0])
            continue
        if op == "HALT":
            graph.emit("H", 0, "Y")
            continue
        dst = args[0]
        if op == "SET":
            clear(dst)
            for _ in range(int(args[1])):
                inc(dst)
            continue
        clone(args[1], "$A")
        output = "$A"
        if len(args) == 3:
            clone(args[2], "$B")
        if op == "ADD":
            move("$B", "$A")
        elif op == "SUB":
            def subtract_one():
                here = unique()
                take("$A", here)
                graph.label(here)
            repeat("$B", subtract_one)
        elif op == "MUL":
            product("$A", "$B", "$C")
            output = "$C"
        elif op == "POW":
            clear("$C")
            inc("$C")
            def power_step():
                product("$C", "$A", "$D")
                move("$D", "$C")
            repeat("$B", power_step)
            output = "$C"
        elif op in ("DIV", "MOD"):
            output = quotient(op == "MOD")
        else:
            assert op == "COPY"
        clear(dst)
        move(output, dst)
    return {"source": program, "labels": labels, "entry": entries,
            "primes": REG, "clock": CLOCK, "code": graph.resolve()}


def kernel(op, d):
    # Each row performs at most one unit move. For a move the second
    # continuation is taken without movement on reaching a blocked face.
    g = Assembler()
    def emit(axis, step, yes=None, no="!"):
        g.emit(axis, step, yes, no)

    basic = {"ID": ["J", 0], "UP": ["a", 1], "DOWN": ["a", -1],
             "BDEC": ["b", -1], "AZ": ["Z", 0], "BZ": ["W", 0]}
    if op in basic:
        return [[*basic[op], "+", "-"]]
    assert op in ("MUL", "DIV", "FLOOR")
    emit("W", 0, 1, "!")  # scratch empty
    emit("Z", 0, "!", 2)  # positive operand
    if op == "MUL":
        g.label("take")
        emit("a", -1, no="return")
        for j in range(d):
            emit("b", 1, "take" if j == d-1 else None,
                 f"undo{j}")
        g.label("return")
        emit("b", -1, no="+")
        emit("a", 1, "return")
        # Remove the partial batch, put back its unit and undo whole batches.
        for j in reversed(range(1, d)):
            g.label(f"undo{j}")
            emit("b", -1)
        g.label("undo0")
        emit("a", 1)
        g.label("rollback")
        for j in range(d):
            emit("b", -1, no="-" if j == 0 else "!")
        emit("a", 1, "rollback")
    else:
        g.label("take")
        for j in range(d):
            emit("a", -1, no="return" if j == 0 or op == "FLOOR" else f"restore{j}")
        emit("b", 1, "take")
        g.label("return")
        emit("b", -1, no="+")
        emit("a", 1, "return")
        if op == "DIV":
            for j in reversed(range(1, d)):
                g.label(f"restore{j}")
                emit("a", 1)
            g.label("rollback")
            emit("b", -1, no="-")
            for j in range(d):
                emit("a", 1, "rollback" if j == d-1 else None)
    return g.resolve()


def count_test(g, prefix, stride, even, odd):
    g.emit("MUL", 22)
    g.emit("UP")
    for r in range(2*stride):
        g.label(f"{prefix}s{r}")
        g.emit("MUL", 11, f"{prefix}s{(r+1) % (2*stride)}",
               f"{prefix}r{r // stride}")
    for bit, target in enumerate([even, odd]):
        g.label(f"{prefix}r{bit}")
        g.emit("DIV", 11, f"{prefix}r{bit}", len(g.rows)+1)
        g.emit("DOWN")
        g.emit("DIV", 22, target)


def make_compressor():
    g = Assembler()
    g.emit("MUL", 22)
    g.emit("UP")
    for r in range(16):
        g.label(f"s{r}")
        g.emit("MUL", 11, f"s{(r+1)%16}", f"undo{r}")
    for r in reversed(range(1, 16)):
        g.label(f"undo{r}")
        g.emit("DIV", 11)
    g.label("undo0")
    for r in range(16):
        g.emit("DIV", 11, no="expand" if r == 0 else "N")
    g.emit("MUL", 2, "undo0")
    g.label("expand")
    g.emit("DIV", 2, no="floor")
    for r in range(15):
        g.emit("MUL", 11, "expand" if r == 14 else None)
    g.label("floor")
    g.emit("DOWN")
    g.emit("FLOOR", 22)
    g.label("scan")
    count_test(g, "first", 1, "even", "odd")
    for bit, label in enumerate(("even", "odd")):
        g.label(label)
        g.emit("UP")
        count_test(g, label, 1, "hit" if bit else "scan", "scan" if bit else "hit")
    g.label("hit")
    g.emit("DOWN", 0, "Y")
    return {"rows": g.resolve(), "labels": g.labels}


def station_job(rom, variant):
    g = Assembler()
    for pc, (op, reg, yes, no) in enumerate(rom["code"]):
        g.label(f"r{pc}")
        if op == "H":
            g.emit("ID", 0, "clean")
        elif op == "I":
            g.emit("MUL", REG[reg])
            g.emit("MUL", CLOCK, f"r{yes}")
        elif op == "D":
            g.emit("DIV", REG[reg], no=len(g.rows)+2)
            g.emit("MUL", CLOCK, f"r{yes}")
            g.emit("MUL", CLOCK, f"r{no}")
        else:
            assert op == "J"
            g.emit("MUL", CLOCK, f"r{yes}")
    g.label("clean")
    for prime in [CLOCK, *REG.values()]:
        if prime not in (2, 19):
            g.emit("DIV", prime, len(g.rows), len(g.rows)+1)
    g.label("scale")
    g.emit("DIV", 19, no="post")
    g.emit("MUL", 2 if variant == 0 else 1, "scale")
    g.label("post")
    for _ in range(variant):
        g.emit("DOWN")
    if variant:
        base, spare = [(5, 7), (7, 5)][variant-1]
        g.label("out")
        g.emit("DIV", base, no="back")
        g.emit("MUL", spare, "out")
        g.label("back")
        g.emit("DIV", spare, no="Y")
        g.emit("MUL", 2*base, "back")
    else:
        g.emit("ID", 0, "Y")
    return {"rows": g.resolve(), "labels": g.labels}



def make_graphs(rom):
    count = Assembler()
    count_test(count, "c", 16, "N", "Y")
    graphs = {"count": {"rows": count.resolve(), "labels": count.labels},
              "bin": make_compressor(), "direct": {"rows": [["ID", 0, "Y", "N"]]},
              "take_y": {"rows": [["BDEC", 0, 0, "Y"]]}}
    for j in range(3):
        move = Assembler()
        move.emit("MUL", 22)
        for _ in range(1 + j):
            move.emit("UP")
        move.emit("MUL", 7, len(move.rows), "Y")
        graphs[f"move{j}"] = {"rows": move.resolve()}
        graphs[f"job{j}"] = station_job(rom, j)
        for prefix, delta in [("plus", "UP"), ("minus", "DOWN")]:
            rows = [["BDEC", 0, 1 if j else 0, "Y"]]
            for r in range(j):
                rows.append([delta, 0, 2 if r == 0 and j == 2 else 0, "N"])
            graphs[f"{prefix}{j}"] = {"rows": rows}
    return graphs


def bank_list():
    # Axes are local a,b,c. Upper case reverses the axis. Domains list
    # conditions on a,b,c. The source expression is XOR of the named bits.
    banks = []

    def bank(name, tier, graph, domain, bits, out, axes="xyz", compare=None):
        banks.append({"name": name, "tier": tier, "graph": graph,
                      "abc": axes, "source_domain": domain, "xor": bits,
                      "yes_face": out, "no_face": None if compare else "M",
                      "compare": compare})

    bank("count", 0, "count", "+0M", ["1"], "M")
    bank("bin", 1, "bin", "+0M", ["count", "count@x+1"], "M")
    for j in range(3):
        bank(f"move{j}", 2, f"move{j}", "+0M", ["bin"], "M")
    for j in range(3):
        bank(f"up{j}", 3, f"plus{j}", "**M", ["rear_point"], "M",
             compare=f"move{j}")
    bank("ordinate", 4, "take_y", "**M", ["rear_point"], "M", "yxz")
    bank("turn", 5, "plus1", "0*M", ["ordinate"], "M")
    bank("seed", 6, "direct", "*0M", ["turn"], "0")
    for j in range(3):
        bank(f"job{j}", 7, f"job{j}", "+00", ["seed"], "0")
    for j in range(3):
        bank(f"down{j}", 8, f"minus{j}", "**0", ["front_point"], "0",
             compare=f"job{j}")
    bank("far0", 9, "direct", "*00", ["job0"], "M")
    bank("far1", 10, "direct", "*00", ["far0"], "M", "xZy")
    return banks


def operator_table(banks, slots):
    # Each schema is evaluated at the centre except PIN_GHOST and L_PAD.
    # Local finite permutations and their averages are specified in Section 31.
    rows = []
    def emit(kind, species, coefficient, guard):
        rows.append([kind, species, coefficient, guard])

    emit("L_PAD", "L", 2**4096, "every offset")
    emit("L_CENTER", "L", -(65**3+1)*2**4096, "true")
    emit("PIN_GHOST", "all except L", 1, "every offset with L=0")
    for entry in banks:
        name, tier = entry["name"], entry["tier"]
        price = 2**(16*(10-tier))
        if entry["compare"]:
            price *= 16
        for kind, target, guard in (
            ("PIN_SLOT", "H,V", "inactive"),
            ("PIN_STOP", "Y,N", "unauthorized"),
            ("STAR2", "role", "enabled"),
            ("SQUARE2", "H", "all four edges")):
            emit(kind, [name, target], price, guard)
    for point, tier, face in (("rear_point", 3, "z=M"), ("front_point", 8, "z=0")):
        price = 2**(16*(10-tier))
        emit("PRICE", point, price, face)
        emit("PIN_POINT", point, 16*price, "off "+face)
    emit("PIN_LINK", "xyz", 1, "inactive")
    emit("FRAME_PIN", "xyz", 1, "within A or within B")
    emit("FLAT2", ["xy", "xz", "yz"], 1, "all four edges")
    emit("FLAT128", "yz", 1, "all four edges")
    emit("STAR64", "D*D", 1, "enabled")
    emit("STAR_SWAP", "binary", 1, "outside A and B")
    emit("PIN_MATTER", "charge", 1, "unmarked")
    emit("PRICE", ["carrierX", "carrierZ"], 1, "enabled")
    emit("CORNER0", "z-link", "q", "x=y=z=0, active, pinned endpoints")
    for p in ("X", "Z"):
        emit("TRANSMIT", p, "-t", "active y bond on A, frame link zero")
        emit("END", p, "-t", "A and job0")
        emit("END", p, "t", "A and front_point")
    return {"radius": 32, "side": 65, "h": H, "ell0": L0, "order": 2**20,
            "normalization": "2^-8192/u", "J": "2^(2^h)", "t": "2^-J",
            "frame": {"A": "z=0", "B": "z=M or (x=y=0 and z>0)"},
            "charge_flags": ["A:job0", "A:front_point", "z=M:far0", "z=M:far1"],
            "group": {"normal_form": "(-1)^s X^a Z^b", "bits": ["s", "a", "b"],
                      "cocycle": "b_left*a_right", "permutation": [1, 0],
                      "characters": {"X": "b", "Z": "a"}},
            "site": slots, "terms": rows}


def build():
    rom = compile_registers()
    graphs = make_graphs(rom)
    operations = sorted({(op, arg) for g in graphs.values() for op, arg, _, _ in g["rows"]})
    kernels = {f"{op}:{arg}": kernel(op, arg) for op, arg in operations}
    for graph in graphs.values():
        graph["roles"] = 2 + sum(len(kernels[f"{op}:{arg}"])
                                 for op, arg, _, _ in graph["rows"])
    banks = bank_list()
    # H slots are indexed by tail and branch, V by tail. Drains also
    # reserve both H slots. Exactly one Y and one N bit per physical bank.
    slots = {"L": 1, "rear_point": 1, "front_point": 1,
             "x-link": 1, "y-link": 7, "z-link": 7, "charge": 1,
             "carrierX": 1, "carrierZ": 1}
    for bank in banks:
        r = graphs[bank["graph"]]["roles"]
        for k, n in (("H", 2*r), ("V", r), ("Y", 1), ("N", 1)):
            slots[bank["name"]+"."+k] = n
    table = operator_table(banks, slots)
    table["qubits"] = sum(slots.values())
    return {"register_machine": rom, "graphs": graphs, "unit": kernels,
            "banks": banks, "box": table}


def walk_step(data, graph, role, a, b, bound):
    """Decode a unit edge. The role is a pair (macro PC, local row) or Y,N."""
    if role in ("Y", "N"):
        return None if b == 0 else (role, a, b-1)
    pc, row = role
    op, k, yes, no = data["graphs"][graph]["rows"][pc]
    axis, step, success, blocked = data["unit"][f"{op}:{k}"][row]
    good = True
    if axis == "a":
        good = 0 <= a + step <= bound
        if good:
            a += step
    elif axis == "b":
        good = 0 <= b + step <= bound
        if good:
            b += step
    elif axis == "Z":
        good = a == 0
    elif axis == "W":
        good = b == 0
    else:
        assert axis == "J"
    code = success if good else blocked
    if isinstance(code, int):
        return (pc, code), a, b
    dest = {"+": yes, "-": no, "!": "N"}[code]
    return ((dest, 0) if isinstance(dest, int) else dest), a, b


if __name__ == "__main__":
    output = build()
    body = json.dumps(output, separators=(",", ":"), sort_keys=True)
    Path("table.run.json").write_text(body+"\n", encoding="utf-8")
    print("Banks", len(output["banks"]), "qubits per site", output["box"]["qubits"],
          "register instructions", len(output["register_machine"]["code"]))

