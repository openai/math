module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourDirect

/-!
# Finite backward spiral

Main-summand route: follow suffix of legs, then m turns of all legs,
with one inverse semilinear Frobenius per turn, then that transform
of tail. Analytic coherence uses only tail endpoint. Core price is
the ideal infinite sum plus a uniform (start-vertex independent)
small truncation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

variable {p : Nat.Primes} {n j : ℕ} {E : Type}

def shrink (p : Nat.Primes) (m : ℕ) := (p.val : ℝ)⁻¹ ^ m

lemma shrink_nn (p : Nat.Primes) (m : ℕ) : 0 ≤ shrink p m := by unfold shrink; positivity

def drum (p : Nat.Primes) (m j N : ℕ) : Fuel where
  k := 2 * (2 * ((m + 1) * (j + 1)) + 2 * (2 * N))
  core := 4 * ((j : ℝ) + 1)
  slow := (N : ℝ) * (2 * shrink p m)

namespace Spiral

open Route

def strip (r : Route p n E (Fin j)) : Fin (j + 1) → Route p n E (Fin j) :=
  Fin.reverseInduction r fun i r => r.cons i

variable (r : Route p n E (Fin j)) (i : Fin (j + 1)) (φ : Fin j → ℝ)

lemma strip_last : strip r (Fin.last _) = r := Fin.reverseInduction_last
lemma strip_cast (i : Fin j) : strip r i.castSucc = (strip r i.succ).cons i :=
  Fin.reverseInduction_castSucc i

def part (φ : Fin j → ℝ) : Fin (j + 1) → ℝ :=
  Fin.reverseInduction 0 fun k b => φ k + b

lemma part_last : part φ (Fin.last _) = 0 := Fin.reverseInduction_last
lemma part_cast (i : Fin j) : part φ i.castSucc = φ i + part φ i.succ :=
  Fin.reverseInduction_castSucc i

lemma size_strip : (strip r i).size + i.val = r.size + j := by
  induction i using Fin.reverseInduction with
  | last => rw [strip_last]; rfl
  | cast i ih => rw [strip_cast, size_cons, ← ih, Fin.val_castSucc, Fin.val_succ]; omega

lemma rate_strip : (strip r i).rate + i.val = r.rate + j := by
  induction i using Fin.reverseInduction with
  | last => rw [strip_last]; rfl
  | cast i ih => rw [strip_cast, rate_cons, ← ih, Fin.val_castSucc, Fin.val_succ]; push_cast; ring

lemma end_strip : (strip r i).ender = r.ender := by
  induction i using Fin.reverseInduction with
  | last => rw [strip_last]
  | cast i ih => rw [strip_cast]; exact ih

lemma ask_strip : (strip r i).ask φ = part φ i + r.ask φ := by
  induction i using Fin.reverseInduction with
  | last => rw [strip_last, part_last, zero_add]
  | cast i ih => rw [strip_cast, ask_cons, part_cast, ih, add_assoc]

/-- From vertex i, m more full laps. -/
def route (β : Move p n E) : ℕ → Fin (j + 1) → Route p n E (Fin j)
 | 0 => strip nil
 | m + 1 => strip ((route β m 0).map β)

variable (β : Move p n E) (m : ℕ)

def dest : Lat p n E → Lat p n E := β.lat^[m]

lemma gleam {X : Sheet p} {f : X.Pt → Lat p n E} (h : Gleam X f) :
    Gleam X (dest β m ∘ f) := by
  unfold dest
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ']; exact β.gleam ih

variable {x : Load p n E (Fin j)}

/-- Loaded keychain walks around the wheel. -/
structure Chain (β : Move p n E) (x : Load p n E (Fin j))
    (v : Fin (j + 1) → Lat p n E) (d : Lat p n E) : Prop where
  src i : (x.key i).src = v i.castSucc
  dst i : (x.key i).dst = v i.succ
  wrap : β.lat (v 0) = v (Fin.last _)
  trail : Post.Trail (v (Fin.last _)) (x.tails.spur ++ x.tails.app) d

variable {β} {v : Fin (j + 1) → Lat p n E} {d : Lat p n E}

lemma Chain.strip_walk (c : Chain β x v d)
    {z} (h : r.Walk x (v (Fin.last _)) z) :
    (strip r i).Walk x (v i) z := by
  induction i using Fin.reverseInduction with
  | last => rwa [strip_last]
  | cast i ih => rw [strip_cast, walk_cons, c.src, c.dst]; exact ⟨rfl, ih⟩

lemma Chain.walk (c : Chain β x v d) :
    (route β m i).Walk x (v i) (dest β m d) := by
  induction m generalizing i with
  | zero => rw [route]; apply c.strip_walk; rw [walk_nil]; exact c.trail
  | succ m ih =>
    rw [route]
    apply c.strip_walk
    rw [← c.wrap, dest, Function.iterate_succ']
    exact (ih 0).map _

variable (β)

lemma size : (route β m i).size ≤ (m + 1) * (j + 1) := by
  induction m generalizing i with
  | zero =>
    rw [route]
    have e := size_strip (nil : Route p n E (Fin j)) i
    have z : (nil : Route p n E (Fin j)).size = 0 := rfl
    rw [z] at e
    omega
  | succ m ih =>
    rw [route, Nat.succ_mul]
    have e := size_strip ((route β m (0 : Fin (j + 1))).map β) i
    rw [size_map] at e
    specialize ih 0
    omega

lemma rate_weak (r : Route p n E (Fin j)) (h : r.rate ≤ j) :
    (strip r i).rate ≤ 2 * (j : ℝ) := by
  linarith [rate_strip r i, Nat.cast_nonneg (α := ℝ) i.val]

lemma two (p : Nat.Primes) : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le

variable {β} (hb : β.rate = (p.val : ℝ)⁻¹)
include hb in
lemma rate : (route β m i).rate ≤ 2 * (j : ℝ) := by
  induction m generalizing i with
  | zero =>
    rw [route]
    apply rate_weak
    exact Nat.cast_nonneg _
  | succ m ih =>
    rw [route]
    apply rate_weak
    rw [rate_map, hb, inv_mul_le_iff₀ (by linarith [two p])]
    exact (ih 0).trans (by gcongr; exact two p)

include hb in
lemma slow : (route β m i).ender.rate = shrink p m := by
  induction m generalizing i with
  | zero => rw [route, end_strip, shrink, pow_zero]; rfl
  | succ m ih =>
    rw [route, end_strip, shrink, pow_succ']
    change β.rate * (route β m (0 : Fin (j + 1))).ender.rate = _
    rw [hb, ih]; rfl

variable (p)
/-- Ideal infinite price. -/
def tip (φ : Fin j → ℝ) := part φ 0 / ((p.val : ℝ) - 1)

def ideal (φ : Fin j → ℝ) (k : Fin (j + 1)) := part φ k + tip p φ

lemma ideal_step (k : Fin j) : ideal p φ k.succ - ideal p φ k.castSucc = -φ k := by
  rw [ideal, ideal, part_cast]
  ring

lemma ideal_end : ideal p φ (Fin.last _) = tip p φ := by rw [ideal, part_last, zero_add]

lemma ideal_zero : ideal p φ 0 = (p.val : ℝ) * tip p φ := by
  have : (p.val : ℝ) - 1 ≠ 0 := by linarith [two p]
  rw [ideal, tip]
  field_simp
  ring

variable {p}

include hb in
lemma ask : (route β m i).ask φ = ideal p φ i - shrink p m * tip p φ := by
  induction m generalizing i with
  | zero =>
    rw [route, ask_strip, ideal, shrink, pow_zero, one_mul, add_sub_cancel_right]
    exact add_zero _
  | succ m ih =>
    rw [route, ask_strip, ask_map, hb, ih, ideal_zero, mul_sub,
      inv_mul_cancel_left₀ (by linarith [two p] : (p.val : ℝ) ≠ 0), ideal]
    rw [shrink, shrink, pow_succ']
    ring

lemma part_abs {a} (h : ∀ k, |φ k| ≤ a) :
    |part φ i| + i.val * a ≤ (j : ℝ) * a := by
  induction i using Fin.reverseInduction with
  | last => rw [part_last, abs_zero, zero_add, Fin.val_last]
  | cast i ih =>
    rw [part_cast, Fin.val_castSucc]
    rw [Fin.val_succ] at ih
    push_cast at ih
    linarith [abs_add_le (φ i) (part φ i.succ), h i]

lemma tip_abs {a} (h : ∀ k, |φ k| ≤ a) :
    |tip p φ| ≤ (j : ℝ) * a := by
  have hp : 1 ≤ (p.val : ℝ) - 1 := by linarith [two p]
  rw [tip, abs_div, abs_of_pos (zero_lt_one.trans_le hp)]
  refine (div_le_self (abs_nonneg _) hp).trans ?_
  simpa using part_abs 0 φ h

variable (β) (w : Fin (j + 1) × Fin (j + 1))

def pair (a b : Lat p n E) : Places p n E Bool
 | false => a
 | true => Move.dual.lat b

def code : Code p n E (Fin j) Bool where
  lane
    | false => route β m w.1
    | true => (route β m w.2).map Move.dual
  order := [false, true]

variable {β}

lemma Chain.code_walk (c : Chain β x v d) :
    (code β m w).Walk x (pair (v w.1) (v w.2)) (pair (dest β m d) (dest β m d)) := by
  intro b
  cases b
  · exact c.walk _ _
  · exact (c.walk _ _).map Move.dual

include hb

lemma license (N) : (code β m w).License (drum p m j N) N where
  nodup := by simp [code]
  full i := by cases i <;> simp [code]
  size := by
    simp only [code, drum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil, add_zero, size_map]
    have h := size w.1 β m
    have k := size w.2 β m
    omega
  rate := by
    simp only [code, drum, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, rate_map]
    rw [show (Move.dual : Move p n E).rate = 1 from rfl, one_mul]
    linarith [rate w.1 m hb, rate w.2 m hb]
  slow := by
    have e : ((route β m w.2).map Move.dual).ender.rate =
        1 * (route β m w.2).ender.rate := rfl
    simp [code, drum, tally, e, slow _ _ hb, two_mul]

lemma code_ask :
    (code β m w).ask φ = (ideal p φ w.1 + ideal p φ w.2) - 2 * shrink p m * tip p φ := by
  simp only [code, Code.ask, tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ask_map]
  rw [show (Move.dual : Move p n E).rate = 1 from rfl, one_mul,
    ask w.1 _ _ hb, ask w.2 _ _ hb]
  ring

end Spiral

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
