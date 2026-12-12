import Additions.Growth
import RobustGap.DefsC3b

open RobustGap LocalField
namespace Additions

/-- Little-endian binary payload, retaining even the high zero bits. -/
def payload (x n : ℕ) : List Bool :=
  (List.range n).map fun k => decide (x / 2^k % 2 = 1)

def padding (b : Bool) (n : ℕ) : List Bool := (List.range n).map fun _ => b

def digits (x : ℕ) := Nat.log 2 x + 1

def header (x : ℕ) : List Bool :=
  padding true (digits x) ++ [false] ++ payload x (digits x)

def body (d j l : ℕ) := header d ++ header j ++ payload l (j^3)

/-- l is the zero-based position. The interpreter is passed i = l + 1. -/
def packet (d j l : ℕ) :=
  body d j l ++ padding false (j^4 - (body d j l).length)

def inputIndex (d j l : ℕ) := Encodable.encode (j,packet d j l)

theorem payload_size (x n : ℕ) : (payload x n).length = n := by simp [payload]

theorem header_size (x : ℕ) : (header x).length = 2 * digits x + 1 := by
  simp [header, padding, payload_size]; omega

theorem body_fits (d j l : ℕ) (hd : d ≤ j) (hj : 4 ≤ j) :
    (body d j l).length ≤ j^4 := by
  simp only [body, List.length_append, header_size, payload_size, digits]
  have hs : 4*j + 6 ≤ j^3 := by
    have hj2 : 16 ≤ j^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right j hj2]
  have hh := Nat.mul_le_mul_right (j^3) hj
  have hd' := Nat.log_le_self 2 d
  have hj' := Nat.log_le_self 2 j
  nlinarith

theorem packet_size (d j l : ℕ) (hd : d ≤ j) (hj : 4 ≤ j) :
    (packet d j l).length = j^4 := by
  simp only [packet, List.length_append, padding, List.length_map, List.length_range]
  exact Nat.add_sub_of_le (body_fits d j l hd hj)

theorem primrec_digits : Primrec digits := by
  have hp : PrimrecRel fun x k : ℕ => 2^k ≤ x :=
    Primrec.nat_le.comp (primrec_denominator.comp Primrec.snd) Primrec.fst
  refine Primrec.succ.comp ((Primrec.nat_findGreatest Primrec.id hp).of_eq fun x => ?_)
  change Nat.findGreatest (fun k => 2^k ≤ x) x = Nat.log 2 x
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self _ _, ?_, ?_⟩
  · intro hx
    exact Nat.pow_log_le_self 2 (fun h => hx (by simp [h]))
  · intro k hk _ h
    exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2) hk).not_ge h

theorem primrec_payload : Primrec₂ payload := by
  have hb : Primrec₂ fun (p : ℕ × ℕ) (k : ℕ) => decide (p.1 / 2^k % 2 = 1) :=
    (primrecRel_iff_primrec_decide.mp (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop))).comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst)
        (primrec_denominator.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.list_map (Primrec.list_range.comp Primrec.snd) hb

theorem primrec_padding (b : Bool) : Primrec (padding b) :=
  Primrec.list_map Primrec.list_range (Primrec.const b)

theorem primrec_header : Primrec header :=
  Primrec.list_append.comp
    (Primrec.list_append.comp ((primrec_padding true).comp primrec_digits) (Primrec.const [false]))
    (primrec_payload.comp Primrec.id primrec_digits)

theorem primrec_inputIndex : Primrec fun x : (ℕ × ℕ) × ℕ => inputIndex x.1.1 x.1.2 x.2 := by
  have hj : Primrec fun x : (ℕ × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun x : (ℕ × ℕ) × ℕ => body x.1.1 x.1.2 x.2 :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_header.comp (Primrec.fst.comp Primrec.fst))
        (primrec_header.comp hj))
      (primrec_payload.comp Primrec.snd (primrec_pow.comp hj (Primrec.const 3)))
  exact Primrec.encode.comp (hj.pair (Primrec.list_append.comp hb
    ((primrec_padding false).comp (Primrec.nat_sub.comp (primrec_pow.comp hj (Primrec.const 4))
      (Primrec.list_length.comp hb)))))

def inputs (d j : ℕ) := (List.range (width j)).map fun l => inputIndex d j l

theorem primrec_inputs : Primrec₂ inputs :=
  Primrec.list_map (Primrec.list_range.comp (primrec_width.comp Primrec.snd)) primrec_inputIndex

/-- The interface for the delayed universal interpreter on well-formed packets.
The start-up delay is measured by the finite step predicate. -/
structure Delayed where
  stopped : ℕ → List Bool → Prop
  correct : ∀ d j l, l < width j → (body d j l).length ≤ j^4 →
    (¬ stopped j (packet d j l)) ∧
    ((∃ t, stopped t (packet d j l)) ↔ (univRun d (Nat.pair d (Nat.pair j (l+1)))).Dom)

end Additions
