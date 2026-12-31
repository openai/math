module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API

/-! # Positive criterion on an interior ray -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} (U : UFrame I) (F : Face) (m : T.Records) (c : Seal.Mode)
  (w : (x.scene U F m).seed.Obj)

/-- Like `Once`, at Y, asking only for tests along a ray of widths. -/
def OnRay (Y : Mint (bare x U F m).studio.heart) (o v : F → ℚ) (P : Paint x m)
    {X : (x.venue U c F m).C.Obj} (f : X ⟶ ((x.scene U F m).gen c).obj w) :
    Prop :=
  ∀ᶠ t : ℚ in atTop, ∃ e : Eyed U F m c w,
    e.Y = Y ∧ e.qty = F.extend (o + t • v) ∧
    (bare x U F m).test.rank e.p = 1 ∧ e.Shows P f
end

class RayAPI : Prop where
  criterion [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : XP.Narrow x} {U : UFrame I} {F : Face} {m : T.Records}
      {c : Seal.Mode} {w : (x.scene U F m).seed.Obj} {a b s}
      {Y : Mint (bare x U F m).studio.heart} {r : ℝ} (o v : F → ℚ)
      {P X Z} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Z ⟶ _} :
    t.Backed U F a m b s → Pos U F m c w P f → Y.Good r → (∀ i, 0 < v i) →
      (Pos U F m c w P g ↔ OnRay U F m c w Y o v P g)

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
