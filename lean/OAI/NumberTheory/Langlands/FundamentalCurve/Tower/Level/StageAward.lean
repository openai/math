module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Blot
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import OAI.NumberTheory.Langlands.StageStrip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.RenewalNarrow

/-!
# Numerical award criterion at Lie levels
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

@[expose] public section
attribute [local instance low] InnerProductSpace.complexToReal

abbrev Loom (L : T.Level) := L.harmonic ⊗π[ℝ] L.harmonic

def Pays (L : T.Level) (τ : L.Loom) (g : Profile L.K) : Prop :=
  crossProj L.harmonic.quat τ =
    -((2:ℝ)⁻¹ • (g.mean L.heightRep).restrictScalars ℝ)

def reliance (L : T.Level) {d : Type} [Fintype d]
    (A : Diagram d B.R.B) (x : d → GaussRat) (u : L.height) : ℝ :=
  (gram A (nc x) (nc x)).re + ‖u‖^2 - 2 * (⟪u.val,B.heightScalar.vec A (nc x)⟫_ℂ).re

def Award (l : t.Label q.G) (f g : Profile q.G) (τ : (lie q).Loom) (δ : ℝ) : Prop :=
  ∃ (d e ι : Type) (_ : Fintype d) (_ : Fintype e) (_ : Fintype ι)
    (u v : ι → (lie q).harmonic) (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (F : Parade B.P r q.G d) (G : Diagram e (lie q).H.B),
    let N := (lie q).realDiagram G
    let w := f.mass + g.mass
    F.Valid l (T.motion q) B.heightScalar ∧ (∃ V, Width.Positive V ∧ 0 < F.shift V) ∧
      (lie q).hScalar.Horizontal G ∧ brank (G 0) = 1 ∧
      (∀ z : TimeGroup q.G, f.right z ⊓ g = 0 →
        F.rain l B.heightScalar w N x y (f.right z) g ≤ δ * (z.scale + 1) * f.mass) ∧
      blot u v
        (fun i => (lie q).reliance (F.slot w f) (x i) (u i))
        (fun i => (lie q).reliance N (y i) (v i)) +
        dist (spread u v) τ ≤ δ

class Awards (T : Tower B) [T.Valid] : Prop where
  earn {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (s : l.RunSetup (T.motion q)) {u} (h : l.Tip u 1)
    {g} (hg : l.Badge g) {τ} (pay : (lie q).Pays τ g) {δ : ℝ} (he : 0 < δ) :
    ∀ᶠ n in atTop, Award l (u n) g τ δ

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
