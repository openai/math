module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Laws.Threshold

/-! Volumes on repeated projections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


lemma PSD.pad [Fintype ι] [Fintype κ] (h : PSD D) :
    PSD (attach D 0 (0 : Sq n κ)) := by
  classical
  let X : Rect n (ι ⊕ κ) ι :=
    of fun i j => Sum.elim (fun i => if i = j then 1 else 0) (fun _ => 0) i
  have he : X * D * Xᴴ = attach D 0 0 := by
    ext (i|i) (j|j) : 1 <;>
      simp [mul_apply, X, attach, ite_mul, mul_ite, apply_ite star]
  exact he ▸ h.sandwich X

/-- Repeated projection over a background. -/
def stack (D : Sq n ι) (p : Mat n) (k : ℕ) (s : ℝ) :=
  attach D 0 (of fun (_ _ : Fin k) => s • p)

lemma Herm.stack {p : Mat n} (hd : Herm A D) (hp : p ∈ A) (hstar : star p = p) (k s) :
    Herm A (stack D p k s) := by
  refine hd.attach Over.zero ⟨?_, fun _ _ => A.toSubmodule.smul_mem s hp⟩
  ext i j : 1
  simp [hstar]

def falling (t : ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, (t-i)

lemma falling_succ (t : ℝ) (k : ℕ) :
    falling t (k+1) = falling t k * (t-k) := Finset.prod_range_succ ..

namespace Laws

variable [Fintype ι] (L : Laws A a V) (hd : Herm A D) (dp : PSD D)
  {p : Mat n} (hp : p ∈ A) (hs : star p = p) (hm : p * p = p)

private def ycol (ι : Type) (p : Mat n) (k : ℕ) : ι ⊕ Fin k → Mat n :=
  Sum.elim 0 fun _ => p

include hp in
omit [Fintype ι] in
private lemma column_y (k) : Column A (ycol ι p k) := by
  rintro (i|i)
  · exact A.zero_mem
  · exact hp

include hs hm in
omit [Fintype ι] in
private lemma dec (D : Sq n ι) (k) (t : ℝ) :
    stack D p k t = attach D 0 0 + t • sqr (ycol ι p k) := by
  ext (i|i) (j|j) : 1 <;> simp [stack,attach,sqr,ycol,hs,hm]

include L hd dp hp hs hm

private lemma recur (k : ℕ) {t : ℝ} (ht : 0 < t) :
    V.v (stack D p (k+1) t) =
      a * theta p * t * V.v (stack D p k t) -
        t^2 * V.R a (stack D p k t) (ycol ι p k) := by
  let e' : Fin k ⊕ Unit ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp)
  let e := (Equiv.sumAssoc ι (Fin k) Unit).trans (Equiv.sumCongr (Equiv.refl _) e')
  let q : Sq n Unit := of fun _ _ => t • p
  have he : (stack D p (k+1) t).submatrix e e =
      attach (stack D p k t) (col (t • ycol ι p k)) q := by
    ext ((i|i)|i) ((j|j)|j) : 1 <;> try rfl
    all_goals simp [e,stack,attach,col,ycol,hs]
  have hd' := hd.stack hp hs k t
  have hq : Herm A q := by
    refine ⟨?_,fun _ _ => A.toSubmodule.smul_mem t hp⟩
    ext i j : 1
    simp [q,hs]
  have ps : PSD (stack D p (k+1) t) := by
    rw [dec hs hm]
    exact dp.pad.add ((psd_sqr _).smul ht.le)
  have hy : Column A (ycol ι p k) := column_y hp k
  rw [← L.perm e (hd.stack hp hs _ _), he,
    L.positive_probe hd' (hy.smul t) hq (he ▸ ps.submatrix e), L.R_smul hd' hy ht]
  simp only [width,q,of_apply,theta_smul]
  ring

omit dp in
private lemma R_projection (k : ℕ) (C : ℝ)
    (ih : ∀ t : ℝ, 0 < t → V.v (stack D p k t) = t^k * C)
    {t : ℝ} (ht : 0 < t) :
    V.R a (stack D p k t) (ycol ι p k) = k * t^(k-1) * C := by
  have h₁ := L.deriv_backward (hd.stack hp hs k t) (column_y hp k) 0
  rw [zero_smul, sub_zero] at h₁
  have hd₀ : HasDerivAt (fun r => t-r) (-1) 0 := (hasDerivAt_id' _).const_sub _
  have hd₂ := (hd₀.pow k).mul_const C
  have hh : HasDerivAt (fun r : ℝ => V.v (stack D p k t - r • sqr (ycol ι p k)))
      (k * (t-0)^(k-1) * (-1) * C) 0 := by
    refine hd₂.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with r hr
    change V.v _ = (t-r)^k * C
    rw [← ih _ (sub_pos.mpr hr), dec hs hm, dec hs hm, sub_smul]
    congr 1
    abel
  have he := (h₁.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hh.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
  simpa using he

lemma stack_volume (k : ℕ) : ∀ t : ℝ, 0 < t →
    V.v (stack D p k t) = t^k * (falling (a*theta p) k * V.v D) := by
  induction k with
  | zero =>
    intro t _
    have h : V.v D = V.v (stack D p 0 t) :=
      L.perm (Equiv.sumEmpty ..).symm (hd.stack hp hs 0 t)
    simpa [falling] using h.symm
  | succ k ih =>
    intro t ht
    rw [L.recur hd dp hp hs hm k ht, L.R_projection hd hp hs hm k _ ih ht, ih t ht,
      falling_succ]
    cases k with
    | zero => simp; ring
    | succ k => simp only [Nat.add_sub_cancel,pow_succ]; ring

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
