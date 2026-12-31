module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.API

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

/-- Suppose a test sees an arrow as inclusion, and sees a scalar as such.
Then it also sees, in any periodic resolution as indicated, the appropriate
piece as the inclusion for the pushed plate. -/
def PerRead : Prop :=
  ∀ [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : XP.Narrow x} {U F a m b s}, t.Backed U F a m b s →
    ∀ {c : Seal.Mode} {w} (e : Eyed (x := x) U F m c w)
      {P X} {f : X ⟶ ((x.scene U F m).gen c).obj w} {τ z},
    e.Shows P f → Compat (m.station U F) τ →
    e.seen.map z ≫ e.mark = e.mark ≫ e.Y.up.map (e.scalar τ) →
    ∀ {Y Z} {i : Y ⟶ X} {p : X ⟶ Z} {j : Z ⟶ X} {q : X ⟶ Y},
    (x.venue U c F m).C.triCat.tri i p →
    (x.venue U c F m).C.triCat.tri j q →
    f ≫ z = q ≫ i ≫ f → e.Shows (P.push τ) (i ≫ f)

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
