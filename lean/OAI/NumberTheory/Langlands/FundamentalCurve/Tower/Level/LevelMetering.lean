module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GenMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic

/-!
# Concrete level metering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Forms Pairing ED
open scoped InnerProductSpace

variable [Division] [HaveHeightSpectrum]
  {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]

lemma harmonic_pull (L : T.Level) (z : L.Z) (x : L.height) :
    L.harmonic.pull z x = L.hPull z x := by
  rw [hPull, TimeGroup.scale]
  have e : Real.sqrt (Real.exp z.1.toAdd) = Real.exp (z.1.toAdd / 2) := by
    nth_rw 1 [← add_halves z.1.toAdd, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [e]
  rfl

variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

def metering : Metering (L.kit L.harmonic) :=
  L.genMetering (LinearIsometryEquiv.refl ℂ L.height)

lemma metering_perp : L.metering.perp = L.transverseFee := rfl

lemma metering_vmap {A : CommAlgCat.{0} B.k} (ρ : A →ₐ[B.k] B.model.R) (p : Phi A) :
    L.metering.vmap ρ p = L.unStable (L.opMeter.v B.model ρ p) := rfl

attribute [local instance low] InnerProductSpace.complexToReal in
lemma metering_proj (A : CommAlgCat.{0} B.k) (ρ : A →ₐ[B.k] B.model.R)
    (p : Phi A) (x : L.harmonic) :
    ⟪x,L.metering.vmap ρ p⟫_ℝ = (⟪L.toSt x,L.opMeter.v B.model ρ p⟫_ℂ).re :=
  congrArg Complex.re (L.toSt.adjoint_inner_right x (L.opMeter.v B.model ρ p))

variable [L.HasToSt] [L.StableHeight]

lemma valid_metering [L.Stable] [L.TransversePrices] [L.Table] (P : L.opMeter.Priced) :
    L.metering.Valid :=
  L.genMetering_valid _ P fun z x => (L.harmonic_pull z x).symm

lemma compat_metering {M : T.Level} [M.CoreScores] [M.HasToSt] [T.FeeLaw] [T.CoherentSt]
    (h : L ≤ M) (hle : L.height ≤ M.height) :
    L.metering.Compat M.metering (AlgHom.id _ _)
      ⟨Submodule.inclusion hle, fun _ => rfl⟩ :=
  L.genMetering_compat _ _ h hle _ fun _ => rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
