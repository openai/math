module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Reduction
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Equivariant polarizations from projective embeddings
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix
open scoped ComplexOrder

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Groups Exponential Siegel Theta Cell MumfordTate
local notation "qb" => algebraMap qbar ℂ

lemma rotParam_quarter : rotParam (Real.pi / 2) = weilParam⁻¹ := by
  ext <;> simp [rotParam, weilParam, Complex.exp_mul_I]

variable {n : Type} [Fintype n] [DecidableEq n]

lemma Rotates.weil [ArchTheory] [ExpTheory] (h : Rotates)
    {A : AGp (Sp qbar)} (av : A.AbVar) [PreconnectedSpace (A.pt qc)] (m : A.Mark qc n) :
    ((hodgeGauge qb weilParam).gl (single A.alg) 1 m.betti).val = (cx m.J)ᵀ := by
  let r : (single A.alg).Frames qb 1 n := Frames.ofB m.betti
  have q := (h av m r rfl).2 (Real.pi / 2)
  rw [rotParam_quarter, rot_quarter, RSys.dual_T, glDual_val,
    Frames.hsys_T, map_inv, inv_inv] at q
  rw [← q, transpose_transpose, ← r.gl_hodgeGauge]
  rfl

private lemma pos_dual {B J : Matrix n n ℂ}
    (jt : Jᴴ = Jᵀ) (hp : (B * Jᵀ).PosDef) :
    IsUnit B ∧ (B⁻¹ * J).PosDef := by
  have q := hp.isUnit
  rw [isUnit_iff_isUnit_det, det_mul] at q
  have ju := isUnit_of_mul_isUnit_right q
  have ju' : IsUnit J := by rwa [det_transpose, ← isUnit_iff_isUnit_det] at ju
  have p := hp.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ju')
  rw [Matrix.mul_inv_rev, jt, ← mul_assoc Jᵀ, mul_nonsing_inv _ ju, one_mul] at p
  exact ⟨(isUnit_iff_isUnit_det B).mpr (isUnit_of_mul_isUnit_left q), p⟩

private lemma sim_dual {B : Matrix n n ℂ} (hB : IsUnit B)
    {c : ℂ} (hc : c ≠ 0) {H : GL n ℂ}
    (h : H.valᵀ * B * H.val = c⁻¹ • B) :
    (glDual H).valᵀ * B⁻¹ * (glDual H).val = c • B⁻¹ := by
  let := ((isUnit_iff_ne_zero.mpr hc).inv).invertible
  have e := congrArg Inv.inv h
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_smul _ _ ((isUnit_iff_isUnit_det _).mp hB),
    invOf_eq_inv, inv_inv] at e
  rwa [glDual_val, transpose_transpose, coe_units_inv, transpose_nonsing_inv, mul_assoc]

private lemma orth_dual {B U : Matrix n n ℂ} (hB : IsUnit B)
    (h : Uᵀ * B * U = B) :
    U * B⁻¹ * Uᵀ = B⁻¹ := by
  have u : IsUnit U.det := by
    rw [← h, isUnit_iff_isUnit_det, det_mul] at hB
    exact isUnit_of_mul_isUnit_right hB
  nth_rw 1 [← h]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc U, mul_nonsing_inv _ u,
    one_mul, mul_assoc, nonsing_inv_mul _ (by rwa [det_transpose]), mul_one]

private lemma rat_dual {B : Matrix n n ℂ}
    (h : ∀ i j, B i j ∈ (algebraMap ℚ ℂ).range) :
    ∃ Q : Matrix n n ℚ, B⁻¹ = Q.map Rat.cast := by
  choose q hq using h
  let Q := Matrix.of q
  have e : Q.map (algebraMap ℚ ℂ) = B := Matrix.ext hq
  refine ⟨Q⁻¹, ?_⟩
  rw [← e]
  let f := algebraMap ℚ ℂ
  symm
  change Q⁻¹.map f = (Q.map f)⁻¹
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    ← RingHom.mapMatrix_apply f Q, ← f.map_det, ← f.map_adjugate, ← map_inv₀]
  ext
  exact map_mul f _ _

/-- Similitude in matrices. -/
lemma matrix_similitude {X : Type} [TopologicalSpace X] {d : ℕ} {x : cohom ℚ X 2}
    {C : ∀ i, cohom ℂ X i → cohom ℂ X i} (p : Polarizing d x C)
    (g : ∀ i, cohom ℂ X i →ₗ[ℂ] cohom ℂ X i)
    (cup : (cupOp ℂ X).Maps (cupOp ℂ X) (fun i => g i))
    (bij : Function.Bijective (g 0)) {a : ℂ} (ha : a ≠ 0)
    (hx : g 2 (extendH ℚ ℂ X 2 x) = a • extendH ℚ ℂ X 2 x)
    {i : ℤ} (b : Module.Basis n ℂ (cohom ℂ X i)) :
    let G := LinearMap.toMatrix b b (g i)
    let B := LinearMap.BilinForm.toMatrix b (p.formC i)
    Gᵀ * B * G = a ^ i • B := by
  have eq : LinearMap.BilinForm.comp (p.formC i) (g i) (g i) = a ^ i • p.formC i :=
    LinearMap.ext (fun v => LinearMap.ext (p.similitudeC p g cup bij ha hx i v))
  dsimp only
  rw [← LinearMap.BilinForm.toMatrix_comp, eq, map_smul]

theorem actionPolar [ArchTheory] (rotates : Rotates)
    (pol : (hodgeGauge qb weilParam).Polarizes) : ActionPolar := by
  intro _ A av n _ _ m ι _ _ e he
  let X := SP.av av
  have := av.connected qc
  obtain ⟨x,hx⟩ := pol.projective ι
  have p := hx A.alg e X.dim av.smooth
    (fun y => X.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace y _) he
  let B := LinearMap.BilinForm.toMatrix (m.bettiAlg av ℂ) (p.formC 1)
  have hp := pol.polar x e p 1
  have pos : (B * (cx m.J)ᵀ).PosDef := by
    dsimp only [B]
    rw [← ordinaryBasis_mark av, ← rotates.weil av m]
    exact (hp.isPolarization m.betti).posDef
  obtain ⟨u,pos'⟩ := pos_dual (by ext; simp [cx]) pos
  refine ⟨_, ?_, pos', ?_, ?_⟩
  · apply rat_dual
    intro i j
    unfold B
    rw [LinearMap.BilinForm.toMatrix_apply, ← m.extendH_bettiAlg av ℂ, ← m.extendH_bettiAlg av ℂ]
    exact hp.rational _ _
  · intro g
    refine sim_dual u g.chi.ne_zero (H := g.h1 av m) ?_
    have sim := matrix_similitude p (fun i => (g.act X i).toLinearMap)
      (fun _ _ _ h => g.cup X h) (g.act X 0).bijective
      (inv_ne_zero g.chi.ne_zero)
      (by erw [extendH_pullH, LinearEquiv.coe_coe,
        g.pull X (SP.projectiveSpace ι), g.hyperplane, map_smul]; rfl)
      (m.bettiAlg av ℂ)
    rw [zpow_one] at sim
    exact sim
  · intro h he
    refine orth_dual u ?_
    have sim := matrix_similitude p (pullH ℂ (h : C(A.alg.pt qc,A.alg.pt qc)))
      (fun _ _ _ h => pullH_cupH _ h) (pullH_bijective _ _ h.isHomeomorph _)
      one_ne_zero
      (by rw [one_smul, extendH_pullH, he])
      (m.bettiAlg av ℂ)
    simp only [zpow_one, one_smul] at sim
    exact sim

end OAI.NumberTheory.Transcendence.MixedTate.Andre
