module

public import OAI.NumberTheory.ShaAV.Mark.Jet
public import OAI.NumberTheory.ShaAV.Inf.Group

/-! ## Formal properties of jets in translated charts -/

@[expose] public section
noncomputable section

namespace SAV.Mark

open MvPowerSeries

variable [NNData] {X : AV} {z : X} {i : X.ι} {L : ℕ} {f g : X → ℂ}

lemma jet_eq (hi : X.coord z i ≠ 0) (hf : f ∈ X.forms L) :
    jet X z i L f =
      (X.lift z + X.param.arc 0).eval (fun y => f y / X.coord y i ^ L) := by
  rw [PV.Inf.lift_add_eval _ _ (PV.Inf.regAt_form_div hf (by simpa using hi))]
  rfl

lemma jet_const :
    constantCoeff (jet X z i L f) = f z / X.coord z i ^ L := by
  simp [jet, ← Aug.res_series]

lemma jet_ev (hi : X.coord z i ≠ 0) {P : MvPolynomial X.ι ℂ}
    (hp : P.IsHomogeneous L) :
    jet X z i L (X.ev P) = MvPolynomial.aeval ((X.lift z + X.param.arc 0).aff i) P := by
  rw [jet_eq hi (X.ev_mem hp)]
  let ξ := X.lift z + X.param.arc 0
  have h : X.coord ξ.base i ≠ 0 := by simpa [ξ]
  rw [ξ.aeval_aff hp, ← ξ.form_ev hp, ← ξ.form_coord (X.ev_mem hp) h]
  rw [mul_comm _ (_ * _), mul_assoc, ← mul_pow,
    Ring.mul_inverse_cancel _ (ξ.unit_coord h), one_pow, mul_one]

lemma jet_add (hi : X.coord z i ≠ 0) (hf : f ∈ X.forms L) (hg : g ∈ X.forms L) :
    jet X z i L (f + g) = jet X z i L f + jet X z i L g := by
  obtain ⟨P,hP,rfl⟩ := X.mem_forms.mp hf
  obtain ⟨Q,hQ,rfl⟩ := X.mem_forms.mp hg
  rw [← map_add, jet_ev hi (hP.add hQ), map_add, jet_ev hi hP, jet_ev hi hQ]

lemma jet_smul (hi : X.coord z i ≠ 0) (c : ℂ) (hf : f ∈ X.forms L) :
    jet X z i L (c • f) = c • jet X z i L f := by
  obtain ⟨P,hP,rfl⟩ := X.mem_forms.mp hf
  have h : (c • P).IsHomogeneous L :=
    (MvPolynomial.homogeneousSubmodule _ ℂ L).smul_mem c hP
  rw [← map_smul, jet_ev hi h, map_smul, jet_ev hi hP]

/-- Jet as a linear map. -/
def jetLM (hi : X.coord z i ≠ 0) (L : ℕ) :
    X.forms L →ₗ[ℂ] MvPowerSeries (Fin X.g) ℂ where
  toFun f := jet X z i L f.val
  map_add' _ _ := jet_add hi (Subtype.property _) (Subtype.property _)
  map_smul' _ _ := jet_smul hi _ (Subtype.property _)

lemma jet_sub (hi : X.coord z i ≠ 0) (hf : f ∈ X.forms L) (hg : g ∈ X.forms L) :
    jet X z i L (f - g) = jet X z i L f - jet X z i L g :=
  (jetLM hi L).map_sub ⟨_,hf⟩ ⟨_,hg⟩

end SAV.Mark
