module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced

/-!
# Level metering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing ED

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]
variable {H : Harmonic L.ground.K} (g : L.height ≃ₗᵢ[ℂ] H)

def genMetering : Metering (L.kit H) where
  perp := L.transverseFee
  vmap ρ := g.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    (L.unStable.toLinearMap.toAddMonoidHom.comp (L.opMeter.v B.model ρ))

lemma genMetering_perp : (L.genMetering g).perp = L.transverseFee := rfl

lemma genMetering_vmap {A : CommAlgCat.{0} B.k} (ρ : A →ₐ[B.k] B.model.R) (p : Phi A) :
    (L.genMetering g).vmap ρ p = g (L.unStable (L.opMeter.v B.model ρ p)) := rfl

variable [L.HasToSt] [L.StableHeight]

lemma genMetering_valid [L.Stable] [L.TransversePrices] [L.Table] (P : L.opMeter.Priced)
    (hg : ∀ z x, g (L.hPull z x) = H.pull z (g x)) :
    (L.genMetering g).Valid where
  toValid := L.kit_valid H
  regular := P.regular
  total := P.carries
  transverse := L.carries_transverseFee
  perp_eq := L.transverseFee_strict
  vmap_sq ρ hρ p := by
    erw [genMetering_vmap, g.norm_map, L.norm_unStable]
    exact (show L.opMeter.Rational ρ from fun x => (hρ x).rat).v_le B.model p
  vmap_comp ρ hρ f p := by
    erw [genMetering_vmap,
      (show L.opMeter.Rational ρ from fun x => (hρ x).rat).v_comp B.model f]
    rfl
  vmap_tr z ρ σ hρ h p := by
    erw [genMetering_vmap,
      ← L.score.stPull_v z (fun x => (hρ x).rat) h,
      L.unStable_pull, hg]
    rfl

lemma genMetering_compat {M : T.Level} [M.CoreScores] [M.HasToSt] [T.FeeLaw] [T.CoherentSt]
    {H' : Harmonic M.ground.K} (g' : M.height ≃ₗᵢ[ℂ] H')
    (h : L ≤ M) (hle : L.height ≤ M.height)
    (i : H →ₗᵢ[ℂ] H') (hi : ∀ x, g' (Submodule.inclusion hle x) = i (g x)) :
    (L.genMetering g).Compat (M.genMetering g') (AlgHom.id _ _) i where
  rat := CoherentSt.mono h
  unit _ := id
  height {x} hx := by
    obtain ⟨w,f,rfl⟩ := L.frame_good.toSound.cover x
    have hf := (L.frame_good.pres w).rat_iff.mp hx
    exact ((M.frame_good.pres w).height (CoherentSt.wire_mono h hf)).trans
      ((L.frame_good.pres w).height hf).symm
  perp hx := (FeeLaw.sameFee L M hx (CoherentSt.mono h hx)).symm
  vmap ρ hρ _ p := by
    erw [genMetering_vmap,
      ← stIncl_v h (show L.opMeter.Rational ρ from fun x => (hρ x).rat),
      unStable_stIncl h hle, hi]
    rfl
