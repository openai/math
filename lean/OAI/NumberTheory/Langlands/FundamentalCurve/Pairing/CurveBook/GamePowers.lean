module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves.GameAlbum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.AlignPowers.GameAlign
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Powers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library

/-!
# Powers assembled on Game
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions CompactlySupported

variable {k : Type} [Field k] [Points k] {K : Kit k}
  {m : Metering K} (d₀ : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

namespace CurveBook

variable [ContinuousConstSMul K.G.Z K.G.Pt] {o : K.G.Retained} (h : CurveBook m o)

/-- Aligned pairs provide the attainments. -/
lemma attains (a : m.AlignPowers d₀) : h.album.Attains d₀ :=
  fun P t p e => (h.powerVerse P).mem (a P t p e)

lemma powers [K.G.DivPull] [HaveOmega k]
    (det : ∀ P, (K.g.powerSetup true K.s o P).Detective (K.g.board true true _)
      ((m.powerLeaf o P).forms.restrictScalars ℝ) (wtT K.H.quat))
    (tc : K.H.TensorCriterion) (ap : K.H.Approximable)
    (a : m.AlignPowers d₀) :
    h.album.Powers d₀ :=
  h.album.powers_of d₀ h.chart h.tight det tc ap (h.attains d₀ a)

lemma aligned_iff (r : h.album.Powers d₀) (a : m.AlignPowers d₀)
    (P : Permission K.G.Z) (t p) :
    Aligned (K.g.powerOrders false K.s true P) (K.g.board false true _)
      (K.full (K.ord P.n)) m t p ↔ wtT K.H.quat t = wtP K.H d₀ P p :=
  ⟨fun e => ((r.sound P).domain t p).mp ((h.powerVerse P).mem e), a P t p⟩

end CurveBook
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
