module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.MixedTate.AV.Addition
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic

/-!
# Theta coordinates of a model

Properties of the projective exponential. Over the algebraic numbers we
obtain local algebraic addition and algebraicity of derivatives at zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}

namespace Model

open AlgebraicGeometry PSpace

variable {S : Scheme.{0}} {s : S.pt ℂ} (X : Model τ s)

/-- Theta coordinates. -/
def coord (z : X.A.Lie s) (i : X.K) : ℂ :=
  θχ i.val τ ((X.mark.lie X.siegel X.eq).symm z) ^ X.d

lemma analyticAt_coord_apply (i : X.K) (z : X.A.Lie s) :
    AnalyticAt ℂ (fun w => X.coord w i) z :=
  ((X.siegel.analyticAt_θχ_z i.val _).comp
    ((X.mark.lie X.siegel X.eq).symm.toContinuousLinearEquiv.analyticAt z)).pow X.d

lemma analyticAt_coord (z : X.A.Lie s) : AnalyticAt ℂ X.coord z :=
  (analyticAt_pi_iff (f := fun i z => X.coord z i)).mpr fun _ => X.analyticAt_coord_apply ..

lemma rep_coord (z : X.A.Lie s) : Rep (X.f.pt (X.A.exp s z).val) (X.coord z) := by
  simpa using! X.rep ((X.mark.lie X.siegel X.eq).symm z)

lemma exists_coord_ne (z : X.A.Lie s) : ∃ i, X.coord z i ≠ 0 :=
  (X.rep_coord z).unimod.exists_isUnit.imp fun _ => IsUnit.ne_zero

lemma coord_ne (z : X.A.Lie s) : X.coord z ≠ 0 :=
  fun e => (X.exists_coord_ne z).choose_spec (congrFun e _)

lemma coord_smul_iff (z w : X.A.Lie s) :
    (∃ c : ℂ, X.coord z = c • X.coord w) ↔ z - w ∈ X.A.lattice s := by
  have := X.closed
  rw [AGp.mem_lattice, map_sub, sub_eq_zero]
  constructor
  · rintro ⟨c, hc⟩
    have h : c ≠ 0 := by
      rintro rfl
      exact X.coord_ne z (hc.trans (zero_smul ..))
    apply AGp.emb_inj X.f
    exact ((X.rep_coord w).eq_iff (X.rep_coord z)).mpr ⟨h.isUnit.unit, hc.symm⟩ |>.symm
  · intro e
    obtain ⟨c, hc⟩ := ((X.rep_coord w).eq_iff (X.rep_coord z)).mp (by rw [e])
    exact ⟨c, hc.symm⟩

/-- Coordinate ratios over index `b`. -/
def ratio (b : X.K) (z : X.A.Lie s) (i : X.K) : ℂ :=
  X.coord z i / X.coord z b

lemma inChart {z : X.A.Lie s} {b : X.K} (h : X.coord z b ≠ 0) :
    InChart (X.f.pt (X.A.exp s z).val) b :=
  (X.rep_coord z).inChart_iff.mpr h.isUnit

lemma analyticAt_ratio_apply {z : X.A.Lie s} {b : X.K} (h : X.coord z b ≠ 0) (i : X.K) :
    AnalyticAt ℂ (fun w => X.ratio b w i) z :=
  (X.analyticAt_coord_apply i z).fun_div (X.analyticAt_coord_apply b z) h

lemma ratio_eq_normVec {z : X.A.Lie s} {b : X.K} (h : X.coord z b ≠ 0) :
    X.ratio b z = normVec b (X.f.pt (X.A.exp s z).val) :=
  funext fun i => (div_eq_iff h).mpr
    (((X.rep_coord z).mul_normVec (X.inChart h) i).symm.trans (mul_comm _ _))

def rawRatio (b i : X.K) : X.A.alg.X.Raw :=
  X.f.rawMap ((PSpace X.K).rawOf _ (PSpace.ratio b i))

lemma ratio_eq_eval {z : X.A.Lie s} {b : X.K} (h : X.coord z b ≠ 0) (i : X.K) :
    X.ratio b z i = (X.A.exp s z).val.eval (X.rawRatio b i) := by
  rw [X.ratio_eq_normVec h, (X.inChart h).normVec_eq_eval, Scheme.pt.eval_pt, rawRatio]

lemma hasFDerivAt_ratio [AGp.ExpTheory] {z : X.A.Lie s} {b : X.K}
    (h : X.coord z b ≠ 0) (i : X.K) :
    HasFDerivAt (fun w => X.ratio b w i)
      (AGp.derivRaw (X.A.exp s z) (X.rawRatio b i)).toContinuousLinearMap z := by
  refine (AGp.hasFDerivAt_exp _ _ ?_).congr_of_eventuallyEq ?_
  · apply Scheme.RegAt.map
    rw [← Scheme.pt.support_pt]
    exact (PSpace X.K).regOn_rawOf _ _ _ (inChart_iff.mp (X.inChart h))
  · filter_upwards [(X.analyticAt_coord_apply b z).continuousAt.eventually_ne h] with w hw
    exact X.ratio_eq_eval hw i

section Arithmetic

variable (X : Model τ qc)

private lemma qc_mem (x : qbar) : qc.toRingHom x ∈ qbar := by
  rw [qc, Sp.toRingHom_pt]
  exact x.property

lemma ratio_zero_mem {b : X.K} (h : X.coord 0 b ≠ 0) (i : X.K) :
    X.ratio b 0 i ∈ qbar := by
  rw [X.ratio_eq_eval h, map_zero, ← map_zero (X.A.ratMap qc), AGp.val_ratMap, Scheme.pt.eval_map]
  exact qc_mem _

lemma fderiv_ratio_mem [AGp.ExpTheory] {b : X.K} (h : X.coord 0 b ≠ 0) (i : X.K)
    (v : X.A.ratLie) :
    fderiv ℂ (fun w => X.ratio b w i) 0 (X.A.extend qc v) ∈ qbar := by
  rw [(X.hasFDerivAt_ratio h i).fderiv, map_zero, AGp.derivRaw_zero]
  change (X.A.extend qc v).tan.raw _ ∈ qbar
  rw [AGp.extend_raw]
  exact qc_mem _

open MvPolynomial in
lemma coord_add_poly {b : X.K} (h : X.coord 0 b ≠ 0) :
    let v z w := Sum.elim (X.ratio b z) (X.ratio b w)
    ∃ P : X.K → MvPolynomial (X.K ⊕ X.K) qbar,
      aeval (v 0 0) (P b) ≠ 0 ∧
      ∀ z w, X.coord z b ≠ 0 → X.coord w b ≠ 0 → ∀ i j,
        X.coord (z+w) i * aeval (v z w) (P j) =
        X.coord (z+w) j * aeval (v z w) (P i) := by
  intro v
  let U := { z : X.A.Lie qc // X.coord z b ≠ 0 }
  have := X.closed
  obtain ⟨P, hP, he⟩ := AGp.add_poly_sample X.f (algebraMap qbar ℂ)
    (fun p : U × U => X.A.exp qc p.1.val) (fun p => X.A.exp qc p.2.val)
    (fun p => X.inChart p.1.property) (fun p => X.inChart p.2.property)
    (⟨0, h⟩, ⟨0, h⟩) (c := b) (by simpa using X.inChart h)
  refine ⟨P, ?_, ?_⟩
  · dsimp only [v]
    rw [X.ratio_eq_normVec h]
    exact hP
  · intro z w hz hw i j
    dsimp only [v]
    rw [X.ratio_eq_normVec hz, X.ratio_eq_normVec hw]
    specialize he (⟨z, hz⟩, ⟨w, hw⟩)
    rw [← map_add] at he
    rcases he with he | he
    · exact (mul_eq_zero_of_right _ (congrFun he j)).trans (mul_eq_zero_of_right _ (congrFun he i)).symm
    · exact (X.rep_coord _).cross he i j

open MvPolynomial in
lemma ratio_add_poly {b : X.K} (h : X.coord 0 b ≠ 0) :
    let v z w := Sum.elim (X.ratio b z) (X.ratio b w)
    ∃ P : X.K → MvPolynomial (X.K ⊕ X.K) qbar,
      aeval (v 0 0) (P b) ≠ 0 ∧
      ∀ z w, X.coord z b ≠ 0 → X.coord w b ≠ 0 → X.coord (z+w) b ≠ 0 → ∀ i,
        X.ratio b (z+w) i * aeval (v z w) (P b) = aeval (v z w) (P i) := by
  obtain ⟨P, hP, he⟩ := X.coord_add_poly h
  exact ⟨P, hP, fun z w hz hw hzw i => by
    rw [ratio, div_mul_eq_mul_div, div_eq_iff hzw, he _ _ hz hw, mul_comm]⟩

end Arithmetic
end Model
end OAI.NumberTheory.Transcendence.Theta
