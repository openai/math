module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Sweep
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Level
import Mathlib.Algebra.BigOperators.Fin

/-!
# Local histogram and disjoint levelness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

variable {D : Base} {X : D.R.Bundle} {j : ℕ}
/-- Specialization on a fixed prime stretch. -/
abbrev Stack.sea (s : Stack X j) (p) [((D.prime p).canSpec).Good] (a b) :=
  s.mist (D.prime p).canSpec a b

def Stack.surge [D.R.Complete] (s : Stack X j) (p) [((D.prime p).canSpec).Good]
    (a b : ℝ) (k : Fin (j+1) → ℝ) (x : X.Cut) : ℝ :=
  bill (s.sea p a b) k (sp X p a b x)

section
variable [D.R.Complete] [D.R.Coherent]
  (s : Stack X j) (p) [((D.prime p).canSpec).Good] (a b : ℝ) (k : Fin (j+1) → ℝ)

theorem Stack.surge_top :
    s.surge p a b k ⊤ = (D.prime p).weight * width a b * bill s.c k ⊤ := by
  unfold surge bill sp
  rw [Finset.mul_sum]
  let σ := (D.prime p).canSpec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [σ.rk_sp, σ.sp_top, top_inf_eq, top_inf_eq]
  change rk (σ.sp _ _ _ _) - _ = _
  rw [σ.rk_sp]; ring

theorem Stack.surge_le (hs : s.Good) (x : X.Cut) :
    s.drift (D.prime p).canSpec a b x ≤
      s.surge p a b k x - (D.prime p).weight * width a b * bill s.c k x := by
  let σ := (D.prime p).canSpec
  have e : (∑ i, (rk (σ.sp a b X x ⊓ σ.sp a b X (s.c i)) -
      (D.prime p).weight * width a b * rk (x ⊓ s.c i))) =
      s.surge p a b k x - (D.prime p).weight * width a b * bill s.c k x := by
    unfold surge bill sp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [σ.rk_sp]
    change _ = rk (σ.sp _ _ _ _ ⊓ σ.sp _ _ _ _) - _ - _
    ring
  rw [← e, Fin.sum_univ_castSucc, s.c.last, σ.sp_top, inf_top_eq, inf_top_eq, σ.rk_sp,
    sub_self, add_zero]
  exact hs.drift_hist ..

end

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]
  [∀ i p, ((A i).prime p).canSpec.Good]
  {R : Rail A n} {w : ℝ} {p : Nat.Primes} {a b : ℝ} {k : Rhythm n}

namespace Rail

def Flat (R : Rail A n) (U : UFrame I) (p : Nat.Primes) (a b : ℝ)
    (k : Rhythm n) (x : R.Cuts) : Prop :=
  Tendsto (fun i => (R.s i).surge p a b (k i) (x i)) U.f (𝓝 0)

private theorem low (h : R.Ready U w) (x : R.Cuts)
    (wt : ∀ i, ((A i).prime p).weight = 1) (a b : ℝ) (k : Rhythm n) :
    ∀ᶠ i in U.f, width a b * R.bill k x i ≤ (R.s i).surge p a b (k i) (x i) := by
  filter_upwards [h.stack] with i hi
  have e := ((R.s i).drift_nonneg _ _ _ _).trans ((R.s i).surge_le p a b (k i) hi (x i))
  rw [wt, one_mul, sub_nonneg] at e
  exact e

theorem flat (h : R.Ready U w) {x y : R.Cuts}
    (wt : ∀ i, ((A i).prime p).weight = 1)
    (ht : R.Level U k ⊤) (hx : R.Level U k x) (hy : R.Level U k y)
    (e : ∀ᶠ i in U.f,
      sp (R.X i) p a b (x i) ⊓ sp (R.X i) p a b (y i) = ⊥ ∧
      sp (R.X i) p a b (x i) ⊔ sp (R.X i) p a b (y i) = ⊤) :
    R.Flat U p a b k x := by

  have c {z} (hz : R.Level U k z) :
      Tendsto (fun i => width a b * R.bill k z i) U.f (𝓝 0) := by
    simpa using Tendsto.const_mul (width a b) hz
  have d := (c ht).sub (c hy)
  rw [sub_self] at d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (c hx) d (low h x wt a b k)
  filter_upwards [e, low h y wt a b k] with i hi hyi
  have hlt : (R.s i).surge p a b (k i) (x i) + (R.s i).surge p a b (k i) (y i) ≤
      (R.s i).surge p a b (k i) ⊤ := by
    unfold Stack.surge
    refine (bill_sup _ _ hi.1).trans ?_
    rw [hi.2, sp, Specialization.sp_top]
  rw [Stack.surge_top, wt, one_mul] at hlt
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hyi).trans hlt)

end Rail

variable [GoodModelAPI]

theorem Rack.Read.flat {m : Rack r R} (rain : ClearRain r) (h : R.Ready U w)
    (wt : ∀ i, ((A i).prime p).weight = 1)
    {x z} (hz : m.Read x z) (hx : R.Level U k x) (hc : ∃ u, R.Ceiling U x u)
    (hf : R.Flat U p a b k x) :
    m.wet p a b (fun i => sp _ p a b (x i)) = sp _ p a b z := by
  symm
  rw [← rdist_eq_zero]
  apply le_antisymm _ (rdist_nonneg ..)
  have d := (Tendsto.sub hf (Tendsto.const_mul (Arith.width a b) hx)).const_mul 2
  rw [mul_zero, sub_self, mul_zero] at d
  apply le_of_tendsto_of_tendsto (hz.drift h rain hc p a b) d
  filter_upwards [h.stack] with i hi
  have e := (R.s i).surge_le p a b (k i) hi (x i)
  rw [wt, one_mul] at e
  exact mul_le_mul_of_nonneg_left e (by norm_num)

theorem Rack.wet_le (m : Rack r R) (h : R.Ready U w) {x y}
    (e : ∀ᶠ i in U.f, x i ≤ y i) :
    m.wet p a b x ≤ m.wet p a b y := by
  rw [m.wet_eq h.active, m.wet_eq h.active]
  exact (r.prime p).win_mono _ ((h.stack.and e).mono fun i hi =>
    (hi.1.stages_wet ((A i).prime p).canSpec a b).mono hi.2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
