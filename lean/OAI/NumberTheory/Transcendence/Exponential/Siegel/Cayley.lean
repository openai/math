module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Cayley parametrization

For a symplectic Lie subalgebra L as in `Loc` and a compatible
complex structure c in L, parametrize all compatible structures in
L by an open ball in `anti c`, the subspace of L anticommuting
with c. With suitable complex-linear coordinates this
parametrization is holomorphic, furnishing a `Param` chart.
Also obtain theta coordinates via immersion (`Param.charted`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open MatrixAnalytic

variable {g : ℕ} {D : Loc g} {c R x : EndMat g}

local notation "𝓙" => Matrix.J (Fin g) ℝ

lemma posDef_pull_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : IsUnit P) :
    (Pᵀ * A * P).PosDef ↔ A.PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff hP

lemma infSp_iff : InfSp x ↔ xᵀ * 𝓙 = -(𝓙 * x) := by
  rw [InfSp, Matrix.IsSymm, transpose_mul, J_transpose, Matrix.mul_neg, neg_eq_iff_eq_neg]

lemma Valid.add_unit (h : Valid R) (hc : Valid c) : IsUnit (R + c) := by
  have := (h.2.add hc.2).isUnit
  rw [← Matrix.mul_add] at this
  exact (IsUnit.mul_iff.mp this).2

/-- Anticommuting subspace. -/
def Loc.anti (D : Loc g) (c : EndMat g) : Submodule ℝ (EndMat g) where
  carrier := {x | x ∈ D.L ∧ c * x = -(x * c)}
  zero_mem' := ⟨D.L.zero_mem, by simp⟩
  add_mem' hx hy := ⟨D.L.add_mem hx.1 hy.1, by
    rw [Matrix.add_mul, Matrix.mul_add, hx.2, hy.2, neg_add]⟩
  smul_mem' a _ hx := ⟨D.L.smul_mem a hx.1, by
    rw [Matrix.smul_mul, Matrix.mul_smul, hx.2, smul_neg]⟩

lemma Loc.mul_mem_anti (hc : c ∈ D.L) (hx : x ∈ D.anti c) : c * x ∈ D.anti c := by
  constructor
  · have := D.bracket_closed hc hx.1
    rw [neg_eq_iff_eq_neg.mp hx.2.symm, sub_neg_eq_add, ← two_smul ℝ] at this
    exact (D.L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp this
  · calc
      _ = c * -(x * c) := congrArg _ hx.2
      _ = _ := by rw [Matrix.mul_neg, Matrix.mul_assoc]

lemma mem_of_mul_mem (M : Submodule ℝ (EndMat g)) (hc : IsUnit c)
    (hs : ∀ y ∈ M, c * y ∈ M) (hx : c * x ∈ M) : x ∈ M := by
  let f : M →ₗ[ℝ] M := (LinearMap.mulLeft ℝ c).restrict hs
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (hc.mul_left_cancel <| congrArg Subtype.val he)
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hi ⟨_, hx⟩
  have : ↑z = x := hc.mul_left_cancel (congrArg Subtype.val hz)
  exact this ▸ z.prop

lemma selfadjoint_of_mem (hx : x ∈ D.anti c) :
    xᵀ * (𝓙 * c) = 𝓙 * c * x := by
  rw [← Matrix.mul_assoc, infSp_iff.mp (D.infSp hx.1), Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hx.2, Matrix.mul_neg]

/-- Ball condition. -/
def SmallAt (c x : EndMat g) : Prop := (𝓙 * c - xᵀ * (𝓙 * c) * x).PosDef

lemma SmallAt.units (h : SmallAt c x) (hx : x ∈ D.anti c) :
    IsUnit (1 + x) ∧ IsUnit (1 - x) := by
  have he : 𝓙 * c - xᵀ * (𝓙 * c) * x = 𝓙 * c * ((1 + x) * (1 - x)) := by
    simp [selfadjoint_of_mem hx, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.mul_add]; abel
  have hu := h.isUnit
  rw [he] at hu
  exact IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).2

lemma Valid.smallAt_zero (hc : Valid c) : SmallAt c 0 := by simpa [SmallAt] using hc.2

lemma Valid.isOpen_small (hc : Valid c) : IsOpen {x | SmallAt c x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hf : Continuous (fun y : EndMat g => 𝓙 * c - yᵀ * (𝓙 * c) * y) := by fun_prop
  filter_upwards [hf.continuousAt.eventually (eventually_posDef hx)] with y hy
  apply hy
  have hs := isHermitian_iff_isSymm.mp hc.2.1
  apply hs.sub
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, hs.eq, transpose_transpose, Matrix.mul_assoc yᵀ]

lemma SmallAt.smul (h : SmallAt c x) (hc : Valid c) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) : SmallAt c (a • x) := by
  have h0 := hc.2.posSemidef.conjTranspose_mul_mul_same x
  rw [conjTranspose_eq_transpose_of_trivial] at h0
  have := h.add_posSemidef (h0.smul (by nlinarith : 0 ≤ 1 - a * a))
  rw [sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel] at this
  rwa [SmallAt, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma cay_eqn :
    (R + c) * x = R - c ↔ R * (1 - x) = c * (1 + x) := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_one,
    eq_sub_iff_add_eq, sub_eq_iff_eq_add]
  constructor
  · intro h
    conv_lhs => rw [← h]
    abel
  · intro h
    conv_rhs => rw [h]
    abel

private lemma metric_identity (hx : x ∈ D.anti c) (h : (R + c) * x = R - c) :
    (1 - x)ᵀ * (𝓙 * R) * (1 - x) = 𝓙 * c - xᵀ * (𝓙 * c) * x := by
  have he := cay_eqn.mp h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, he, ← Matrix.mul_assoc 𝓙,
    ← Matrix.mul_assoc, transpose_sub, transpose_one,
    Matrix.sub_mul, Matrix.one_mul, selfadjoint_of_mem hx,
    Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul]
  abel

/-- Cayley transform (point from chart parameter). -/
def cay (c x : EndMat g) : EndMat g := (1 + x)⁻¹ * (c * (1 + x))

def uncay (c R : EndMat g) : EndMat g := (R + c)⁻¹ * (R - c)

lemma add_mul_cay (hu : IsUnit (1 + x)) (c : EndMat g) :
    (1 + x) * cay c x = c * (1 + x) :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hu)

lemma Valid.add_mul_uncay (hr : Valid R) (hc : Valid c) :
    (R + c) * uncay c R = R - c :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (hr.add_unit hc))

@[simp] lemma cay_zero (c : EndMat g) : cay c 0 = c := by simp [cay]

private lemma cay_aux (hc : Valid c) (hD : c ∈ D.L) (hx : x ∈ D.anti c) (hs : SmallAt c x) :
    Valid (cay c x) ∧ cay c x ∈ D.L ∧ (cay c x + c) * x = cay c x - c := by
  obtain ⟨hu, hu'⟩ := hs.units hx
  have he := add_mul_cay hu c
  have hc' : c ∈ D.anti x := ⟨hD, neg_eq_iff_eq_neg.mp hx.2.symm⟩
  have ha : cay c x ∈ D.anti x := by
    apply mem_of_mul_mem _ hu
    · intro y hy
      rw [Matrix.add_mul, Matrix.one_mul]
      exact (D.anti x).add_mem hy (Loc.mul_mem_anti hx.1 hy)
    · rw [he, Matrix.mul_add, Matrix.mul_one, hx.2]
      exact (D.anti x).add_mem hc' ((D.anti x).neg_mem (Loc.mul_mem_anti hx.1 hc'))
  have hrel : (cay c x + c) * x = cay c x - c := by
    rw [cay_eqn, ← he, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      ha.2, sub_eq_add_neg]
  refine ⟨⟨?_, ?_⟩, ha.1, hrel⟩
  · apply hu.mul_left_cancel
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, he, ← Matrix.mul_assoc,
      hc.1, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]
  · rwa [← posDef_pull_iff hu', metric_identity hx hrel]

lemma cay_spec (hc : Valid c) (hD : c ∈ D.L) (hx : x ∈ D.anti c) (hs : SmallAt c x) :
    Valid (cay c x) ∧ cay c x ∈ D.L ∧ uncay c (cay c x) = x := by
  obtain ⟨hv, hmem, he⟩ := cay_aux hc hD hx hs
  exact ⟨hv, hmem, (hv.add_unit hc).mul_left_cancel <|
    (hv.add_mul_uncay hc).trans he.symm⟩

lemma uncay_mem (hc : Valid c) (hD : c ∈ D.L) (hr : Valid R) (hR : R ∈ D.L) :
    uncay c R ∈ D.anti c := by
  have he := hr.add_mul_uncay hc
  have ha : uncay c R ∈ D.anti (R + c) := by
    apply mem_of_mul_mem _ (hr.add_unit hc) (fun _ => Loc.mul_mem_anti (D.L.add_mem hR hD))
    rw [he]
    refine ⟨D.L.sub_mem hR hD, ?_⟩
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, hc.1, hr.1]
    abel
  refine ⟨ha.1, (hr.add_unit hc).mul_left_cancel ?_⟩
  have hi : (R + c) * c = R * (R + c) := by
    rw [Matrix.add_mul, Matrix.mul_add, hc.1, hr.1, add_comm]
  rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, he,
    Matrix.mul_neg, ← Matrix.mul_assoc, he, Matrix.mul_sub, Matrix.sub_mul, hc.1, hr.1]
  abel

lemma uncay_spec (hc : Valid c) (hD : c ∈ D.L) (hr : Valid R) (hR : R ∈ D.L) :
    uncay c R ∈ D.anti c ∧ SmallAt c (uncay c R) ∧ cay c (uncay c R) = R := by
  have ha := uncay_mem hc hD hr hR
  have he := hr.add_mul_uncay hc
  have hu : IsUnit (1 - uncay c R) := by
    have hi : (R + c) * (1 - uncay c R) = c + c := by
      rw [Matrix.mul_sub, Matrix.mul_one, he]
      abel
    exact (IsUnit.mul_iff.mp (hi.symm ▸ hc.add_unit hc)).2
  have hs : SmallAt c (uncay c R) := by
    rw [SmallAt, ← metric_identity ha he, posDef_pull_iff hu]
    exact hr.2
  refine ⟨ha, hs, hu.mul_right_cancel ?_⟩
  rw [cay_eqn.mp (cay_aux hc hD ha hs).2.2, cay_eqn.mp he]

lemma analyticAt_cay (hu : IsUnit (1 + x)) (c : EndMat g) :
    AnalyticAt ℝ (cay c) x := by
  unfold cay
  fun_prop

lemma analyticAt_uncay (hu : IsUnit (R + c)) :
    AnalyticAt ℝ (uncay c) R := by
  unfold uncay
  fun_prop

/-! ## Coordinates -/

open Complex (I)
open Filter Topology

variable {τ τ' : Mat g}

/-- W after applying the given real endomorphism. -/
def wam (τ : Mat g) : EndMat g →ₗ[ℝ] Matrix (Fin g) (Idx g) ℂ where
  toFun z := W τ * cx z
  map_add' _ _ := by rw [cx_add, Matrix.mul_add]
  map_smul' _ _ := by rw [cx_smul, Matrix.mul_smul, RingHom.id_apply]

lemma IsSiegel.wam_injective (h : IsSiegel τ) : Function.Injective (wam τ) := by
  intro A B hAB
  ext i j
  suffices (fun k => A k j) = (fun k => B k j) from congrFun this i
  apply h.WReal_bijective.1
  exact funext fun k => congrArg (fun M => M k j) hAB

lemma cay_coords (h : τ ∈ loc D) :
    ∃ (d : ℕ) (f : (Fin d → ℂ) →ₗ[ℝ] EndMat g)
      (b : EndMat g →ₗ[ℝ] (Fin d → ℂ)),
      (∀ u, f u ∈ D.anti (C τ)) ∧
      (∀ u, b (f u) = u) ∧ (∀ x ∈ D.anti (C τ), f (b x) = x) ∧
      ∀ u, AnalyticAt ℂ (fun t => W τ * cx (f t)) u := by
  let U := D.anti (C τ)
  let V := U.map (wam τ)
  have hi : ∀ y ∈ V, I • y ∈ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, Loc.mul_mem_anti h.2 hx, ?_⟩
    change W τ * cx (C τ * x) = I • (W τ * cx x)
    rw [cx_mul, ← Matrix.mul_assoc, h.1.W_C, Matrix.smul_mul]
  let B : Submodule ℂ (Matrix (Fin g) (Idx g) ℂ) := { V with
    smul_mem' := fun z _ hy => by
      rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      exact V.add_mem (V.smul_mem _ hy) (V.smul_mem _ (hi _ hy))
  }
  obtain ⟨l, hl⟩ := (wam τ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.1.wam_injective)
  have hl' (x) : l (wam τ x) = x := LinearMap.congr_fun hl x
  let d := Module.finrank ℂ B
  let e : (Fin d → ℂ) ≃ₗ[ℂ] B := (Module.finBasis ℂ B).equivFun.symm
  let j := B.subtype.comp e.toLinearMap
  let f := l.comp (j.restrictScalars ℝ)
  have hf (u) : f u ∈ U ∧ wam τ (f u) = j u := by
    obtain ⟨x, hx, he⟩ := (show j u ∈ V from (e u).property)
    change l (j u) ∈ U ∧ wam τ (l (j u)) = j u
    rw [← he, hl']
    exact ⟨hx, rfl⟩
  have hfi : Function.Injective f := by
    intro u v huv
    apply e.injective
    apply Subtype.ext
    exact (hf u).2.symm.trans ((congrArg _ huv).trans (hf v).2)
  obtain ⟨b, hb⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hfi)
  have hb' (u) : b (f u) = u := LinearMap.congr_fun hb u
  refine ⟨d, f, b, fun u => (hf u).1, hb', ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu⟩ := e.surjective ⟨wam τ x, x, hx, rfl⟩
    have : f u = x := h.1.wam_injective <|
      (hf u).2.trans (congrArg Subtype.val hu)
    rw [← this, hb']
  · intro u
    exact (j.toContinuousLinearMap.analyticAt u).congr
      (Eventually.of_forall fun t => (hf t).2.symm)

lemma W_intertwine (h : IsSiegel τ) (h' : IsSiegel τ')
    {P : EndMat g} (hP : P * C τ' = C τ * P) :
    W τ * cx P = (W τ * cx P).toCols₂ * W τ' := by
  apply h'.eq_mul_W
  rw [Matrix.mul_assoc, ← cx_mul, hP, cx_mul, ← Matrix.mul_assoc, h.W_C, Matrix.smul_mul]

/-- Holomorphic fractional linear expression from an intertwiner. -/
lemma frac_intertwine (h : IsSiegel τ) (h' : IsSiegel τ')
    {P : EndMat g} (hP : P * C τ' = C τ * P) (hu : IsUnit P) :
    let L := W τ * cx P
    IsUnit L.toCols₂ ∧ τ' = L.toCols₂⁻¹ * L.toCols₁ := by
  intro L
  have he : L = L.toCols₂ * W τ' := W_intertwine h h' hP
  have hu' : IsUnit L.toCols₂ := by
    have hi : L * cx P⁻¹ = W τ := by
      rw [show L = W τ * cx P from rfl, Matrix.mul_assoc, ← cx_mul,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), cx_one, Matrix.mul_one]
    rw [he, Matrix.mul_assoc] at hi
    exact IsUnit.of_mul_eq_one _ (congrArg toCols₂ hi)
  refine ⟨hu', ?_⟩
  rw [show L.toCols₁ = L.toCols₂ * τ' from congrArg toCols₁ he,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hu')]

lemma analyticAt_frac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f k : E → Mat g} {p : E → EndMat g} {u : E}
    (h : ∀ᶠ t in 𝓝 u, IsSiegel (f t) ∧ IsSiegel (k t) ∧
      p t * C (k t) = C (f t) * p t ∧ IsUnit (p t))
    (ha : AnalyticAt ℂ (fun t => W (f t) * cx (p t)) u) :
    AnalyticAt ℂ k u := by
  have h' := h.mono fun t ht => frac_intertwine ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  exact ((ha.toCols₂.matrix_inv h'.self_of_nhds.1).matrix_mul ha.toCols₁).congr
    (h'.mono fun _ ht => ht.2.symm)

private lemma cay_ball_connected (hc : Valid c) {d : ℕ}
    (f : (Fin d → ℂ) →ₗ[ℝ] EndMat g) :
    IsConnected {u | SmallAt c (f u)} := by
  have hs : StarConvex ℝ 0 {u | SmallAt c (f u)} := by
    rw [starConvex_zero_iff]
    intro x hx a ha ha'
    change SmallAt _ _
    rw [map_smul]
    exact SmallAt.smul hx hc ha ha'
  exact (hs.isPathConnected (by simpa using hc.smallAt_zero)).isConnected

lemma fderiv_injective_of_left {d : ℕ} {f : (Fin d → ℂ) → Mat g}
    {b : Mat g → (Fin d → ℂ)} {u}
    (hf : AnalyticAt ℂ f u) (hb : AnalyticAt ℝ b (f u))
    (hl : ∀ᶠ t in 𝓝 u, b (f t) = t) : Function.Injective (fderiv ℂ f u) := by
  have hd := hb.differentiableAt.hasFDerivAt.comp u
    (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have he := hd.unique ((hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq hl)
  exact Function.LeftInverse.injective (g := fderiv ℝ b (f u)) (fun v =>
    DFunLike.congr_fun he v)

lemma loc_param (hne : (loc D).Nonempty) : ∃ d, Nonempty (Param (loc D) d) := by
  obtain ⟨τ, h⟩ := hne
  obtain ⟨d, f, b, hf, hb, hb', han⟩ := cay_coords h
  have hc := h.1.valid
  let U := {u | SmallAt (C τ) (f u)}
  have ho : IsOpen U := hc.isOpen_small.preimage (LinearMap.continuous_of_finiteDimensional f)
  let p := fun u => ofC (cay (C τ) (f u))
  let q := fun z => b (uncay (C τ) (C z))
  have hq (z) (hz : z ∈ loc D) : AnalyticAt ℝ q z :=
    (b.toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_uncay (hz.1.valid.add_unit hc)).comp hz.1.analyticAt_C)
  have hl (u) (hu : u ∈ U) : p u ∈ loc D ∧ q (p u) = u := by
    obtain ⟨hv, hm, he⟩ := cay_spec hc h.2 (hf u) hu
    refine ⟨⟨hv.ofC_siegel, by unfold p; rwa [hv.C_ofC]⟩, ?_⟩
    unfold q p; rw [hv.C_ofC, he, hb]
  have hp : AnalyticOnNhd ℂ p U := by
    intro u hu
    apply analyticAt_frac (f := fun _ => τ) (p := fun t => 1 + f t)
    · filter_upwards [ho.mem_nhds hu] with t ht
      have hv := (cay_spec hc h.2 (hf t) ht).1
      have hunit := (SmallAt.units ht (hf t)).1
      exact ⟨h.1, hv.ofC_siegel, by unfold p; rw [hv.C_ofC, add_mul_cay hunit], hunit⟩
    · simp_rw [cx_add, Matrix.mul_add]
      exact analyticAt_const.fun_add (han u)
  refine ⟨d, ⟨U, ho, cay_ball_connected hc f, p, hp, ?_, q,
    (fun z hz => (hq z hz).continuousAt.continuousWithinAt), hl, ?_⟩⟩
  · intro u hu
    apply fderiv_injective_of_left (hp u hu) (hq _ (hl u hu).1)
    filter_upwards [ho.mem_nhds hu] with t ht using (hl t ht).2
  · intro z hz
    obtain ⟨hx, hs, he⟩ := uncay_spec hc h.2 hz.1.valid hz.2
    change SmallAt _ _ ∧ ofC _ = z
    unfold q; rw [hb' _ hx, he, hz.1.ofC_C]
    exact ⟨hs, rfl⟩

/-! ## Theta coordinates -/

variable {d : ℕ} {S : Set (Mat g)}

open Module

lemma extract_duals {K ι : Type*} [Field K] (f : ι → Dual K (Fin d → K))
    (h : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ a : Fin d → ι, ∀ v, (∀ j, f (a j) v = 0) → v = 0 := by
  have hs : Submodule.span K (Set.range f) = ⊤ := by
    have hb : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
      refine eq_bot_iff.mpr (fun v hv => h v fun i => ?_)
      exact (Submodule.mem_dualCoannihilator v).mp hv _
        (Submodule.subset_span ⟨i, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span K (Set.range f)), hb, Submodule.dualAnnihilator_bot]
  let b := Basis.ofSpan hs.ge
  let e := (Pi.basisFun K (Fin d)).dualBasis.indexEquiv b
  choose a ha using fun j => Basis.ofSpan_subset hs.ge ⟨e j, rfl⟩
  refine ⟨a, fun v hv => h v fun i => ?_⟩
  have hz : Dual.eval K (Fin d → K) v = 0 := by
    apply b.ext
    intro k
    obtain ⟨j, rfl⟩ := e.surjective k
    exact ha j ▸ hv j
  exact LinearMap.congr_fun hz (f i)

lemma analytic_inverse {f : (Fin d → ℂ) → Fin d → ℂ} {u}
    (hf : AnalyticAt ℂ f u) (hi : Function.Injective (fderiv ℂ f u)) :
    ∃ b, AnalyticAt ℂ b (f u) ∧
      (∀ᶠ x in 𝓝 u, b (f x) = x) ∧ (∀ᶠ t in 𝓝 (f u), f (b t) = t) := by
  let L := (fderiv ℂ f u).toLinearMap
  let i := (LinearEquiv.ofBijective L ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (i : _ →L[ℂ] _) u := hf.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph f
  have hu : u ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  exact ⟨e.symm, e.analyticAt_symm' (i := i) hu hf rfl,
    e.eventually_left_inverse hu, e.eventually_right_inverse (e.map_source hu)⟩

lemma inverse_coords {ι : Type*} (f : ι → (Fin d → ℂ) → ℂ) {u}
    (hf : ∀ i, AnalyticAt ℂ (f i) u)
    (h : ∀ v, (∀ i, fderiv ℂ (f i) u v = 0) → v = 0) :
    ∃ a : Fin d → ι,
      let F := fun x j => f (a j) x
      ∃ b, AnalyticAt ℂ b (F u) ∧
        (∀ᶠ x in 𝓝 u, b (F x) = x) ∧ (∀ᶠ t in 𝓝 (F u), F (b t) = t) := by
  obtain ⟨a, ha⟩ := extract_duals (fun i => (fderiv ℂ (f i) u).toLinearMap) h
  refine ⟨a, analytic_inverse (.pi (fun j => hf (a j))) ?_⟩
  rw [fderiv_pi (fun j => (hf (a j)).differentiableAt), injective_iff_map_eq_zero]
  exact fun v hv => ha v (congrFun hv)

lemma Param.fderiv_symm (p : Param S d) (hs : ∀ τ ∈ S, IsSiegel τ) {u} (hu : u ∈ p.U)
    (v) : (fderiv ℂ p.param u v).IsSymm := by
  let L := (transposeLinearEquiv (Fin g) (Fin g) ℂ ℂ).toContinuousLinearEquiv
  have he : L ∘ p.param =ᶠ[𝓝 u] p.param := by
    filter_upwards [p.isOpen.mem_nhds hu] with x hx
    exact (hs _ (p.left x hx).1).1
  have hd := (p.analytic u hu).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp u hd).unique (hd.congr_of_eventuallyEq he)) v

lemma Param.charted (p : Param S d) (hs : ∀ τ ∈ S, IsSiegel τ) : ThetaCharted S d := by
  intro τ hτ χ hχ
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ p.U, p.param u = τ := ⟨_, p.right τ hτ⟩
  have ht := hs _ hτ
  let ι := {a : TChar g // θ₀ a (p.param u) ≠ 0}
  let f := fun (i : ι) x => θ₀ i x / θ₀ χ x
  have hf (i) : AnalyticAt ℂ (f i) (p.param u) :=
    (ht.analyticAt_θ₀ _).fun_div (ht.analyticAt_θ₀ _) hχ
  have hi (v) (hv : ∀ i, fderiv ℂ (f i ∘ p.param) u v = 0) : v = 0 := by
    apply p.immersive u hu
    rw [map_zero]
    apply ht.theta0_immersion hχ _ (p.fderiv_symm hs hu v)
    intro a ha
    have H := hv ⟨a, ha⟩
    rw [fderiv_comp _ (hf _).differentiableAt (p.analytic u hu).differentiableAt] at H
    exact H
  obtain ⟨a, b, hb, hl, hr⟩ := inverse_coords (fun i => f i ∘ p.param)
    (fun i => (hf i).comp (p.analytic u hu)) hi
  refine ⟨fun j => (a j).val, fun j => (a j).prop, ?_⟩
  intro y
  have he : b (y (p.param u)) = u := hl.self_of_nhds
  have hum : b (y (p.param u)) ∈ p.U := he.symm ▸ hu
  change AnalyticAt ℂ b (y (p.param u)) at hb
  change ∀ᶠ t in 𝓝 (y (p.param u)), y (p.param (b t)) = t at hr
  refine ⟨p.param ∘ b, (p.analytic _ hum).comp hb, ?_, ?_⟩
  · filter_upwards [hb.continuousAt (p.isOpen.mem_nhds hum), hr] with t hmem hY
    exact ⟨(p.left _ hmem).1, hY⟩
  · have hc := p.continuousInv _ hτ
    rw [ContinuousWithinAt, (p.left u hu).2] at hc
    filter_upwards [hc.eventually hl, self_mem_nhdsWithin] with x hx hxS
    change b (y (p.param (p.inv x))) = _ at hx
    rw [(p.right x hxS).2] at hx
    exact (congrArg p.param hx).trans (p.right x hxS).2

lemma ThetaCharted.retract (hc : ThetaCharted S d) (h : IsSiegel τ) (hs : τ ∈ S) :
    ∃ r, AnalyticAt ℂ r τ ∧ ∀ᶠ x in 𝓝 τ, r x ∈ S ∧ (x ∈ S → r x = x) := by
  obtain ⟨b, hb⟩ := h.exists_theta0_nonzero
  obtain ⟨a, -, f, hf, hr, hl⟩ := hc τ hs b hb
  let y := fun x i => θ₀ (a i) x / θ₀ b x
  have hy : AnalyticAt ℂ y τ :=
    .pi fun _ => (h.analyticAt_θ₀ _).fun_div (h.analyticAt_θ₀ _) hb
  refine ⟨f ∘ y, hf.comp hy, ?_⟩
  filter_upwards [hy.continuousAt.eventually hr, eventually_nhdsWithin_iff.mp hl] with x hx hx'
  exact ⟨hx.1, hx'⟩

lemma analytic_loc {f : ℂ → Mat g} {z} (hf : AnalyticAt ℂ f z) (h : f z ∈ loc D)
    (hq : ∃ᶠ t in 𝓝[≠] z, f t ∈ loc D) :
    ∀ᶠ t in 𝓝 z, f t ∈ loc D := by
  obtain ⟨_, p⟩ := loc_param ⟨_, h⟩
  obtain ⟨r, hr, hev⟩ := (p.some.charted fun _ h => h.1).retract h.1 h
  have he := hf.continuousAt.eventually hev
  have hid : r ∘ f =ᶠ[𝓝 z] f :=
    ((hr.comp hf).frequently_eq_iff_eventually_eq hf).mp
      ((hq.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono fun t ht => ht.2.2 ht.1)
  filter_upwards [he, hid] with t ht ht'
  exact ht' ▸ ht.1

end OAI.NumberTheory.Transcendence.Exponential.Siegel
