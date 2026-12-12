module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.IteratedPeriods.RelativeFiltrationDegree
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Duality and Tate twisting for monodromy filtrations

AdmissibleBoundary boundary data dualize using hodgeNumber_interval descriptions of the
double graded pieces. Tate twisting shifts both filtrations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Monodromy Matrix Groups Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]
variable {W M G : Fil n} {F : ℂ → Fil n} {N T : Matrix n n ℂ}

/-! ## Tate twists -/

public lemma Monodromy.IsRelativeFiltration.translate (h : IsRelativeFiltration N W M) (b : ℤ) :
    IsRelativeFiltration N (fun j => W (j+b)) (fun a => M (a+b)) := by
  have low j a :
      iteratedGradedDenominator (fun j => W (j+b)) (fun a => M (a+b)) j a = iteratedGradedDenominator W M (j+b) (a+b) := by
    simp only [iteratedGradedDenominator, ← add_sub_right_comm]
  refine ⟨⟨fun j => h.map_W _, ?_, ?_⟩, ?_⟩
  · intro a
    simpa only [add_sub_right_comm] using h.map_M (a+b)
  · intro j i x
    rw [low, low, ← add_sub_right_comm, add_right_comm j (i : ℤ)]
    exact h.inj _ i x
  · intro j i y
    simp_rw [low, ← add_sub_right_comm, add_right_comm j (i : ℤ)]
    exact h.surj _ i y

public lemma AdmissibleBoundary.tate (h : AdmissibleBoundary T W F) (a : ℤ) :
    AdmissibleBoundary T (fun j => W (j + 2*a)) (fun z p => F z (p+a)) where
  quasi := h.quasi
  nil := h.nil
  exp := h.exp
  boundary := by
    obtain ⟨H,r,e⟩ := h.boundary
    let D : MHS n :=
      ⟨fun j => H.W (j + 2*a), fun p => H.F (p+a), fun _ => H.defined_W _, by
        simpa only [← neg_add, sub_neg_eq_add, two_mul] using H.opposed.shift (-a) (-a)⟩
    refine ⟨D,r.translate _,fun d hd => ?_⟩
    obtain ⟨g,an,zero,pres,flag⟩ := e d hd
    exact ⟨g,an,zero,pres.mono fun q hq j => hq _,flag.mono fun z hz p => hz (p+a)⟩

/-! ## Interval isomorphisms and duality -/

namespace Monodromy

def GradedIsomorphism (f : Endo n) (A B C D : CoordinateSubspace n) : Prop :=
  GradedInjection f A B C D ∧ GradedSurjective f B C D

omit [DecidableEq n] [Fintype n] in
lemma gradedIsomorphism_iff (f : Endo n) (A B C D : CoordinateSubspace n) :
    GradedIsomorphism f A B C D ↔ A = B ⊓ C.comap f ∧ D = C ⊔ B.map f := by
  constructor
  · rintro ⟨emb,onto⟩
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ (sup_le emb.cd
      (Submodule.map_le_iff_le_comap.mpr emb.map))⟩
    · exact fun x hx => ⟨emb.ab hx, (emb.iff x (emb.ab hx)).mpr hx⟩
    · exact fun x hx => (emb.iff x hx.1).mp hx.2
    · intro y hy
      obtain ⟨x,hx,e⟩ := onto y hy
      rw [← sub_sub_self (f x) y]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨_,hx,rfl⟩) (Submodule.mem_sup_left e)
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨inf_le_left, le_sup_left, Submodule.map_le_iff_le_comap.mp le_sup_right,
      fun x hx => (and_iff_right hx).symm⟩, ?_⟩
    intro y hy
    obtain ⟨c,hc,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨x,hx,?_⟩
    simpa using C.neg_mem hc

omit [DecidableEq n] in
lemma GradedIsomorphism.dual {A B C D : CoordinateSubspace n} (h : GradedIsomorphism N.mulVecLin A B C D) :
    GradedIsomorphism Nᵀ.mulVecLin (dotPerp D) (dotPerp C) (dotPerp B) (dotPerp A) := by
  obtain ⟨rfl,rfl⟩ := (gradedIsomorphism_iff ..).mp h
  rw [gradedIsomorphism_iff, dotPerp_sup, dotPerp_map, dotPerp_inf, dotPerp_comap]
  exact ⟨rfl,rfl⟩

lemma weightIntersection_isomorphism (w : FiniteIncreasingFiltration W) (h : IsRelativeFiltration N W M) (j : ℤ) (i : ℕ) :
    GradedIsomorphism (N^i).mulVecLin
      (weightIntersection W M (j-1) (j+i)) (weightIntersection W M j (j+i))
      (weightIntersection W M (j-1) (j-i)) (weightIntersection W M j (j-i)) := by
  refine ⟨band_lef w h.toIsWeakRelativeFiltration j i, ?_⟩
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨x,hx,e⟩ := h.surj j i u hu
  refine ⟨x, Submodule.mem_sup_left hx, ?_⟩
  rw [lower_band w] at e
  rw [← sub_sub]
  exact Submodule.sub_mem _ e.2 (Submodule.mem_sup_right hv)

def dualIncreasingFiltration (W : Fil n) : Fil n :=
  fun j => dotPerp (W (-1-j))

omit [DecidableEq n] in
lemma finiteIncreasingFiltration_dual (h : FiniteIncreasingFiltration W) : FiniteIncreasingFiltration (dualIncreasingFiltration W) where
  mono _ _ le := dotPerp_anti (h.mono (by omega))
  bot := by
    obtain ⟨j,e⟩ := h.top
    exact ⟨-1-j, by rw [dualIncreasingFiltration, sub_sub_self, e, dotPerp_top]⟩
  top := by
    obtain ⟨j,e⟩ := h.bot
    exact ⟨-1-j, by rw [dualIncreasingFiltration, sub_sub_self, e, dotPerp_bot]⟩

omit [DecidableEq n] in
lemma dual_weightIntersection (m : FiniteIncreasingFiltration M) (W : Fil n) (j a : ℤ) :
    weightIntersection (dualIncreasingFiltration W) (dualIncreasingFiltration M) j a = dotPerp (weightIntersection W M (-1-j) (-a)) := by
  simp only [weightIntersection, dualIncreasingFiltration, dotPerp_sup, dotPerp_inf]
  rw [show -1-a = -a-1 by omega, show -1-(a-1) = -a by omega]
  conv_lhs => rw [sup_comm]
  conv_rhs => rw [sup_comm, sup_inf_assoc_of_le _ (dotPerp_anti (m.pred _))]

omit [DecidableEq n] in
lemma dual_map {S S' : CoordinateSubspace n} (h : S.map N.mulVecLin ≤ S') :
    (dotPerp S').map Nᵀ.mulVecLin ≤ dotPerp S := by
  rw [Submodule.map_le_iff_le_comap, ← dotPerp_map]
  exact dotPerp_anti h

lemma relativeFiltration_dual (w : FiniteIncreasingFiltration W) (m : FiniteIncreasingFiltration M) (h : IsRelativeFiltration N W M) :
    IsRelativeFiltration (-Nᵀ) (dualIncreasingFiltration W) (dualIncreasingFiltration M) := by
  rw [← neg_one_smul ℂ Nᵀ]
  refine IsRelativeFiltration.smul ?_ (neg_ne_zero.mpr one_ne_zero)
  let b := weightIntersection (dualIncreasingFiltration W) (dualIncreasingFiltration M)
  have bi (j : ℤ) (i : ℕ) :
      GradedIsomorphism (Nᵀ^i).mulVecLin
        (b (j-1) (j+i)) (b j (j+i))
        (b (j-1) (j-i)) (b j (j-i)) := by
    simp only [b, dual_weightIntersection m, ← transpose_pow]
    rw [show -1-(j-1) = -j by omega, show -1-j = -j-1 by omega,
        show -(j+i) = -j-i by omega, show -(j-i) = -j+i by omega]
    exact (weightIntersection_isomorphism w h (-j) i).dual
  refine relative_of_band (finiteIncreasingFiltration_dual w) (fun j i => (bi j i).1) (fun j i => (bi j i).2)
    (fun j => dual_map (h.map_W _)) ?_
  intro a
  apply dual_map
  rw [show -1-a = -1-(a-2)-2 by omega]
  exact h.map_M _

end Monodromy

/-! ## Dual log -/

namespace Monodromy

variable {t : GL n ℂ}

lemma isUnip_dual (h : IsUnip t) : IsUnip (glDual t) := by
  have ht : IsUnip (t⁻¹) := by
    -- Also IsUnip.inv; avoid larger import.
    rw [← nilExp_nilLog h, ← nilExp_neg]
    exact isUnip_nilExp _
  rw [IsUnip, glDual_val]
  simpa only [transpose_sub, transpose_one] using isNilpotent_transpose_iff.mpr ht

public lemma isUnipotentCover_dual (t : GL n ℂ) (d : ℕ) :
    IsUnipotentCover (glDual t).val d ↔ IsUnipotentCover t.val d := by
  unfold IsUnipotentCover
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow]
  change 0 < d ∧ IsUnip (glDual (t^d)) ↔ 0 < d ∧ IsUnip (t^d)
  refine and_congr_right fun _ => ⟨?_, isUnip_dual⟩
  intro h
  simpa only [glDual_glDual] using isUnip_dual h

public lemma IsQuasiUnipotent.dual (h : IsQuasiUnipotent t.val) : IsQuasiUnipotent (glDual t).val := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,(isUnipotentCover_dual t d).mpr hd⟩

lemma nilLog_dual (h : IsUnip t) :
    nilLog (glDual t) = -(nilLog t)ᵀ := by
  rw [← transpose_neg, ← nilLog_inv h]
  simp only [nilLog, glDual_val, transpose_sum, transpose_smul, transpose_pow,
    transpose_sub, transpose_one]

public lemma logarithm_dual (h : IsQuasiUnipotent t.val) :
    logarithm (glDual t).val = -(logarithm t.val)ᵀ := by
  -- The sets of covering degrees agree.
  have same : h.dual.choose = h.choose := by
    congr 1
    exact funext fun d => propext (isUnipotentCover_dual t d)
  rw [logarithm, dite_eq_left h.dual, logarithm, dite_eq_left h, same,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow,
    transpose_smul, ← smul_neg]
  have hu : IsUnip (t^h.choose) := by
    rw [IsUnip, Units.val_pow_eq_pow_val]
    exact h.choose_spec.2
  exact congrArg (_ • ·) (nilLog_dual hu)

/-! ## Dual extension -/

open MatrixAnalytic NormedSpace

lemma exp_dual (N : Matrix n n ℂ) (z : ℂ) :
    exp (z • -Nᵀ) = (exp (z • N))⁻¹ᵀ := by
  rw [smul_neg, ← transpose_smul, ← transpose_neg, Matrix.exp_transpose, Matrix.exp_neg]

lemma perp_map {A : Matrix n n ℂ} (h : IsUnit A) (S : Submodule ℂ (n → ℂ)) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).map A⁻¹ᵀ.mulVecLin := by
  simpa only [glSub_eq_map, glDual_val, Matrix.coe_units_inv, IsUnit.unit_spec]
    using dotPerp_glSub h.unit S

lemma perp_preserves {A : Matrix n n ℂ} (h : IsUnit A) {S : Submodule ℂ (n → ℂ)}
    (hs : S.map A.mulVecLin ≤ S) :
    (dotPerp S).map A⁻¹ᵀ.mulVecLin ≤ dotPerp S := by
  have k : MatStable h.unit.val S := by
    exact Submodule.map_le_iff_le_comap.mp hs
  have r := k.dotPerp_dual.map_le
  rwa [glDual_val, Matrix.coe_units_inv, IsUnit.unit_spec] at r

public lemma HasLimitHodgeFiltration.dual {d : ℕ} (hd : 0 < d) (h : HasLimitHodgeFiltration N W F d G) :
    HasLimitHodgeFiltration (-Nᵀ) (fun j => dotPerp (W (-1-j)))
      (fun z p => dotPerp (F z (1-p))) d (fun p => dotPerp (G (1-p))) := by
  obtain ⟨g,an,zero,pres,flag⟩ := h

  have hu : ∀ᶠ q in 𝓝 0, IsUnit (g q) := by
    simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact an.matrix_det.continuousAt.eventually_ne (by simp [zero])
  have tends : Tendsto (qCover d) (comap Complex.im atTop) (𝓝 0) :=
    (Function.Periodic.qParam_tendsto (Nat.cast_pos.mpr hd)).mono_right nhdsWithin_le_nhds
  refine ⟨fun q => (g q)⁻¹ᵀ, (an.matrix_inv (by simp [zero])).matrix_transpose,
    by simp [zero], ?_, ?_⟩
  · filter_upwards [hu,pres] with q hq hp j using perp_preserves hq (hp _)
  · filter_upwards [flag,tends.eventually hu] with z hf hq p
    rw [hf, perp_map ((Matrix.isUnit_exp _).mul hq), Matrix.mul_inv_rev, transpose_mul, exp_dual]

end Monodromy

open Monodromy

public lemma AdmissibleBoundary.dual {t : GL n ℂ} (h : AdmissibleBoundary t.val W F)
    (hw : ∃ H : MHS n, H.W = W) :
    AdmissibleBoundary (glDual t).val (fun j => dotPerp (W (-1-j)))
      (fun z p => dotPerp (F z (1-p))) where
  quasi := h.quasi.dual
  nil := by
    rw [logarithm_dual h.quasi]
    exact (isNilpotent_transpose_iff.mpr h.nil).neg
  exp d hd := by
    rw [logarithm_dual h.quasi, exp_dual, h.exp d ((isUnipotentCover_dual t d).mp hd),
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← map_pow, glDual_val, Matrix.coe_units_inv]
  boundary := by
    obtain ⟨H,r,e⟩ := h.boundary
    have w : FiniteIncreasingFiltration W := by
      obtain ⟨H',rfl⟩ := hw
      exact (weaklyOpposed H'.opposed).w
    rw [logarithm_dual h.quasi]
    exact ⟨H.dual, relativeFiltration_dual w (weaklyOpposed H.opposed).w r,
      fun d hd => (e d ((isUnipotentCover_dual t d).mp hd)).dual hd.1⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
