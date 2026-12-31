module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Run
import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Routes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Low

/-!
# Directed sheet costs

A sheet carries lattices in two axes, each with its own lattice data.
We can move the sheet by one and the same unit on the two axes before
estimating costs. Compare det:directed; we measure both directed
differences since we want a second difference estimate instead of a
sum of probe prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve Trop ED
open Filter Topology

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {L : Type*} [Lattice L] [Nonempty L]

def Flows (r : LatticeData k R L) : Prop :=
  ∀ (A : L) (X Y : System k R) (b c : ℕ → L),
    (∀ n, r.Exact (X^n) A (b n)) →
    (∀ n, r.Exact (Y^n) A (c n)) →
    Tendsto (fun n => r.δ (c n) (b n) / n) atTop
      (𝓝 (r.alpha (X.term - Y.term)⁺))

variable [Division] [Algebra K0 k] {d : ℕ}
  {p : Framed k (Spread d) R} {D : Trop k R} {c : Dial} (T : Toll c p D)

namespace Toll

def dest (n : ℕ) (s t : Bool) := n • (T.q • sheet c d s t)
def unit (n : ℕ) (s t : Bool) := ((T.route s t).pow n).turn

def lot (r : LatticeData k R L) (A : Width (Spread d) → L) (n : ℕ) (s t : Bool) : L :=
  r.perm (T.unit n s t) (A (T.dest n s t))

def cost (r : LatticeData k R L) (A : Width (Spread d) → L) (n : ℕ) : ℝ :=
  r.δ (T.lot r A n true false) (T.lot r A n false false) +
    r.δ (T.lot r A n false true) (T.lot r A n true true)

variable {r : LatticeData k R L} {A : Width (Spread d) → L}

theorem flow (hr : Flows r) (ha : p.Accurate r A) :
    Tendsto (fun n => T.cost r A n / n) atTop (𝓝 (T.q * r.alpha |D|)) := by
  have h (s t n) : r.Exact (T.x s t ^ n) (A 0) (T.lot r A n s t) :=
    ((T.route s t).pow n).exact ha
  have f := hr (A 0) _ _ _ _ (h false false) (h true false)
  rw [T.lift] at f
  have g := hr (A 0) _ _ _ _ (h true true) (h false true)
  rw [← neg_sub, T.lift] at g
  have i := f.add g
  have e : |T.q • D| = T.q • |D| := by
    apply Trop.ext
    intro t
    rw [eval_abs, map_nsmul, map_nsmul, eval_abs, abs_nsmul]
  rw [← map_add, posPart_neg, posPart_add_negPart, e, map_nsmul, nsmul_eq_mul] at i
  simpa only [cost, add_div] using i

end Toll

variable {L' : Type*} [Lattice L'] [Nonempty L']
  {r : LatticeData k R L} {A : Width (Spread d) → L}
  {r' : LatticeData k R L'} {A' : Width (Spread d) → L'}
  {B : ℝ} {I : ℕ → Width (Spread d) → ℝ}

/-- One-scale estimate. For arbitrary pair of widths U,V, reframe
each by a unit simultaneously on both axes. -/
def Slides (r : LatticeData k R L) (A : Width (Spread d) → L)
    (r' : LatticeData k R L') (A' : Width (Spread d) → L')
    (w : ℝ) (i : Width (Spread d) → ℝ) : Prop :=
  ∀ U V u v, i U - i V ≤ w *
    (r.δ (r.perm v (A V)) (r.perm u (A U)) +
     r'.δ (r'.perm v (A' V)) (r'.perm u (A' U)))

include T in
theorem slides_pay
    (hr : Flows r) (ha : p.Accurate r A)
    (hr' : Flows r') (ha' : p.Accurate r' A')
    (h : ∀ n, 0 < n → Slides r A r' A' (span B n) (I n)) :
    PaysAt c B I (r.alpha |D| + r'.alpha |D|) := by
  intro a haD
  have q : 0 < (T.q : ℝ) := by exact_mod_cast T.qpos
  have f := (T.flow hr ha).add (T.flow hr' ha')
  rw [← mul_add] at f
  obtain ⟨m,hm⟩ := eventually_atTop.1 (f.eventually_lt_const (mul_lt_mul_of_pos_left haD q))
  rw [frequently_atTop]
  intro b
  let n := T.q * (m+b+1)
  let l := (m+b+1) * n
  have he : n^2 = l * T.q := by unfold l n; ring
  have hn : m+b+1 ≤ n := Nat.le_mul_of_pos_left _ T.qpos
  have hl : m+b+1 ≤ l := Nat.le_mul_of_pos_right _ (by omega)
  have hi := h n (by omega)
  refine ⟨n, by omega, le_trans ?_ (mul_le_mul_of_nonneg_left
    (b := T.cost r A l + T.cost r' A' l) ?_ (by unfold span; positivity))⟩
  · have hw s t : scale n (sheet c d s t) = T.dest l s t := by
      rw [scale_eq, he, mul_smul]; rfl
    simp only [jump, hw, Toll.cost, Toll.lot]
    linear_combination
      hi (T.dest l false false) (T.dest l true false)
        (T.unit l false false) (T.unit l true false) +
      hi (T.dest l true true) (T.dest l false true)
        (T.unit l true true) (T.unit l false true)
  · have e := (hm l (by omega)).le
    rw [← add_div, div_le_iff₀ (by exact_mod_cast (by omega : 0 < l))] at e
    rw [show (n : ℝ)^2 = l * (T.q : ℝ) by exact_mod_cast he]
    linear_combination e

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
