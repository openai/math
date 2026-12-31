module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotBulk

/-!
# Invariant for Neville steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Surf

structure Jig (n : ℕ) where
  e : ℕ
  lag_ok : Bulk e (lag n)
  node_ok a : Bulk e (node (n := n) a)
  cost {a b : Fin n} : a ≠ b → ∃ r, Bulk e r ∧ (node b - node a) * r = lag n

variable {n k : ℕ}

def Jig.rate (g : Jig n) := g.e+1+1+g.e

abbrev Slots (n) := Multiset (Fin n)

def gap (a : Fin n) : WireZ[X] := X - C (node a)

def tooth (s : Slots n) := (s.map gap).prod

abbrev Tape (n k) := Fin n → Fin k → WireZ[X]

def readout (p : Tape n k) (i : ℕ) :=
  ∑ a, ∑ u, p a u * C (θ (node a) i u.val)

def bill (n m : ℕ) : WireZ[X] := C (lag n ^ m)

def Stage (g : Jig n) (k : ℕ) (s : Slots n) (m : ℕ) :=
  ∃ p : Tape n k, (∀ a u, Pack (g.rate*m) (p a u)) ∧
    ∀ i, (readout p i).degree < m ∧
      tooth s ∣ bill n m * X^i - readout p i


lemma tooth_cons (a : Fin n) (s : Slots n) : tooth (a ::ₘ s) = gap a * tooth s := by
  simp [tooth]

lemma tooth_degree (s : Slots n) : (tooth s).degree = s.card := by
  induction s using Multiset.induction with
  | empty => simp [tooth]
  | cons a s ih =>
    rw [tooth_cons, degree_mul, ih, gap, degree_X_sub_C,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

variable {p q : WireZ[X]} {m : ℕ}

lemma low_sub (hp : p.degree < m) (hq : q.degree < m) : (p-q).degree < m :=
  (degree_sub_le ..).trans_lt (max_lt hp hq)

lemma low_scale (hp : p.degree < m) (r : WireZ) : (C r * p).degree < m := by
  rw [degree_mul]
  refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
  rwa [zero_add]

lemma low_gap (hp : p.degree < m) (a : Fin n) :
    (gap a * p).degree < (m+1 : ℕ) := by
  rw [degree_mul, gap, degree_X_sub_C, Nat.cast_add, Nat.cast_one, add_comm]
  exact WithBot.add_lt_add_right (by simp) hp


variable {g : Jig n} {s : Slots n}

lemma Stage.finish (h : Stage g k s m) (hs : s.card = m) :
    ∃ t : Tape n k, (∀ a u, Pack (g.rate*m) (t a u)) ∧
      ∀ i, i < m → readout t i = bill n m * X^i := by
  obtain ⟨t,ht,e⟩ := h
  refine ⟨t,ht,fun i hi => ?_⟩
  obtain ⟨d,h⟩ := e i
  by_contra ne
  have k := degree_le_of_dvd h (sub_ne_zero.mpr (Ne.symm ne))
  rw [tooth_degree, hs] at k
  exact k.not_gt (low_sub
    (low_scale (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hi) _) d)

lemma stage_empty : Stage g k 0 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => Pack.zero, ?_⟩
  simp [readout,tooth]


lemma readout_mix (r x y : WireZ[X]) (v w : Tape n k) (i : ℕ) :
    readout (fun c u => r * (x * v c u - y * w c u)) i =
      r * (x * readout v i - y * readout w i) := by
  simp_rw [readout, mul_assoc, sub_mul, mul_assoc, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma tooth_div {a : Fin n} (ha : a ∈ s) (hp : tooth (s.erase a) ∣ p) :
    tooth s ∣ gap a * p := by
  rw [← Multiset.cons_erase ha, tooth_cons]
  exact mul_dvd_mul_left _ hp

/-- Neville interpolation step, with a common difference denominator. -/
lemma stage_step {a b : Fin n} (e : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (h₁ : Stage g k (s.erase a) m) (h₂ : Stage g k (s.erase b) m) :
    Stage g k s (m+1) := by
  obtain ⟨v,hv,pv⟩ := h₁
  obtain ⟨w,hw,pw⟩ := h₂
  obtain ⟨r,hr,pr⟩ := g.cost e
  refine ⟨fun c u => C r * (gap a * v c u - gap b * w c u), fun c u => ?_, fun i => ?_⟩
  · refine ((((hv c u).shift (g.node_ok a)).sub
      ((hw c u).shift (g.node_ok b))).scale hr).mono ?_
    rw [Nat.mul_succ, Jig.rate]
    omega
  rw [readout_mix]
  refine ⟨low_scale (low_sub (low_gap (pv i).1 a) (low_gap (pw i).1 b)) r, ?_⟩

  have cost : C r * (gap a - gap b) = C (lag n) := by
    rw [← pr, map_mul, map_sub, gap, gap]
    ring
  have e : bill n (m+1) = bill n m * (C r * (gap a - gap b)) := by
    rw [cost, bill, pow_succ, map_mul]; rfl
  rw [e]
  convert dvd_mul_of_dvd_right
    (dvd_sub (tooth_div ha (pv i).2) (tooth_div hb (pw i).2)) (C r) using 1
  ring

end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
