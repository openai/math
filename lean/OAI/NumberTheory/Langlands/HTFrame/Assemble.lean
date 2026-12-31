module

public import OAI.NumberTheory.Langlands.HTFrame.Inputs
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.NumberTheory.Langlands.LiftAPI
import OAI.NumberTheory.Langlands.HTFrame.Operations
import OAI.NumberTheory.Langlands.HTFrame.Unique

/-!
# Assembly of the geometric APIs via frames
-/


set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.HTFrame

open Analysis.Langlands ArithmeticGeometry.Langlands


open FRep Module ClosureHom

variable {p : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Transport a Cp frame to a different choice of p-adic lift. -/
lemma IsFrame.conjugate {K : Type} [Field K] (c : ClosureHom ℚ_[p] K) (σ α : Gp p)
    {A : AbsGal K → Matrix ι ι (QpBar p)} {w : ι → ℤ} {M : Matrix ι ι (Cp p)}
    (h : IsFrame c (α * σ) A w M) :
    IsFrame (c.comp (auto α)) σ A w (α⁻¹ • M) := by
  let f := MulSemiringAction.toRingHom _ (Cp p) α⁻¹
  refine ⟨h.1.map f.mapMatrix, ?_⟩
  filter_upwards [h.2] with g hg
  have hcoeff : ((A g).map (coeff (α * σ))).map f = (A g).map (coeff σ) := by
    ext
    change α⁻¹ • algebraMap _ (Cp p) (α • (_ : QpBar p)) = _
    rw [Cp.smul_algebraMap, inv_smul_smul]
    rfl
  have hd (x : ℚ_[p]) : (diagonal w (algebraMap _ _ x)).map f =
      diagonal w (algebraMap _ _ x) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.map_apply, diagonal, Matrix.diagonal_apply_eq, map_zpow₀]
      rw [show f (algebraMap _ _ x) = _ from Cp.smul_algebraMap_base _ α⁻¹ _]
    · simp [diagonal, hij]
  rw [comp_galMap_apply, auto_galMap_apply, mul_smul, smul_inv_smul, mul_smul, ← hcoeff]
  change _ * (c.galMap g • M).map f = _
  rw [← Matrix.map_mul, hg, Matrix.map_mul, hd]
  rfl

variable [PeriodRings] [Sen.TateH0]

public lemma frameAPI (I : AllInputs) : GeoFrameAPI where
  htFrame {K} _ _ _ {p} _ {X} h c hc τ σ hσ _ _ _ b := by
    let c₀ := pClosure K p τ.resChar_eq
    have hc₀ : Isometry c₀.base := isometry_pClosure _ _ _
    obtain ⟨α, rfl⟩ := c₀.exists_auto c (ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p)
      _ _ hc₀.continuous hc.continuous)
    obtain ⟨w, M, hm, hw⟩ := (I K p).frame h c₀ hc₀ τ (α * σ) hσ b
    have hm' := hm.conjugate ..
    exact ⟨⟨_, _, hm'⟩, fun _ _ hz => hw.trans (hm'.weights hz hc)⟩

public lemma liftAPI (I : AllInputs) : GeoLiftAPI where
  localGeometric_iff c hc := (I _ _).iff_admissible c hc
  localHT_eq h c hc τ := by
    have := frameAPI I
    obtain ⟨σ, hσ⟩ := c.exists_map_label hc τ
    obtain ⟨w, M, hm, hw⟩ := (I _ _).frame h c hc τ σ hσ (finBasis _ _)
    rw [hw, (h.htFrame c hc τ σ hσ _).2 w M hm]

public lemma api (I : AllInputs) : GeoAPI where
  loc K _ _ _ p _ := by
    have := frameAPI I
    have cl := (I K p).closure
    exact {
      toGeoLocalClosure := cl
      iso_localHT e := (I K p).iso e
      localHT_card := card
      localHT_tensor := tensor
      localHT_dual := dual
      localHT := ses
      localHT_exterior := exterior
      localHT_tateLine := tate
      localHT_galRes h _ _ _ _ f hf τ :=
        galRes f hf τ h ((localGeometric_galRes_iff f hf).mpr h)
      localHT_map h σ τ := HTFrame.map σ τ h (h.map σ)
      localHT_eq := openKer
    }

end OAI.NumberTheory.Langlands.HTFrame
