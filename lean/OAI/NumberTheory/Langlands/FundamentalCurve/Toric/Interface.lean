module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Point
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Local.HBLocal
public import OAI.NumberTheory.Langlands.Valid

/-!
# Interfaces on the concrete ordinary axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp OC

/-- Properties of ordinary axes. -/
class AxesAPI : Prop where
  law {B : Base} [B.Valid] {s} (r : Realization s B) {a : ℝ} :
    0 ≤ a → (axes r a).Law
  local_law {B : Base} [B.Valid] {s} (r : Realization s B) (a : ℝ) :
    HB.Local B (axes r a)
  bracket {B : Base} [B.Valid] {s} (r : Realization s B) :
    BrLaw (B := B) (axes r) (brackets r)

/-- Extraction. -/
class ExtractAPI : Prop where
  point {B : Base} [B.Valid] {s} (r : Realization s B)
    {G : Type} [Finite G] [Nonempty G] (S : SectorRay B G) (σ : Set Nat.Primes) :
    S.Good → S.r ∉ σ → Plentiful σ →
    ReturnI (axes r) S σ → ReturnII (axes r) (brackets r) S σ →
      Point (Nat.card G) S.r σ

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
