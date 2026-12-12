module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberGerms

/-!
# The finite level sheaf maps

Statement. Uses/adapts this project throughout (especially `IteratedPeriods.Etale.FiberGerms`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Cell OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

/-- Actual maps of the étale cohomology sheaves.
Compute over any base change; in particular using any chord. -/
class Harmony : Prop where
  pull {S : Scheme.{0}} {X Y : Cell (SFT S)} (f : X ⟶ Y)
      (m : ℕ) [NeZero m] (i : ℤ) (hX : FiberGerms X) (hY : FiberGerms Y) :
    ∃ F : ∀ x, Y.relHet (ZMod m) i x →ₗ[ZMod m] X.relHet (ZMod m) i x,
      (hY.sheets m i).Map (hX.sheets m i) (fun x => F x) ∧
      ∀ {T : Scheme.{0}} {u : T ⟶ S} {A B : Cell (SFT T)} {g : A ⟶ B}
        {l : Along A X u} {r : Along B Y u}
        (hl : l.IsCart) (hr : r.IsCart) (_sq : l.Comm r g f)
        {x : S.GeomPt} (t : x.Lift u) (a),
        F x (hr.germHet _ _ t a) =
          hl.germHet _ _ t (pullEX (SFT.forget _) _ _ g a)
  connecting {S : Scheme.{0}} {X Y : Cell (SFT S)} (f : X ⟶ Y)
      (m : ℕ) [NeZero m] {i j : ℤ} (e : i+1=j) (hX : FiberGerms X) (hc : FiberGerms (cone f)) :
    ∃ F : ∀ x, X.relHet (ZMod m) i x →ₗ[ZMod m] (cone f).relHet (ZMod m) j x,
      (hX.sheets m i).Map (hc.sheets m j) (fun x => F x) ∧
      ∀ {T : Scheme.{0}} {u : T ⟶ S} {A B : Cell (SFT T)} {g : A ⟶ B}
        {l : Along A X u} {r : Along B Y u}
        (hl : l.IsCart) (hr : r.IsCart) (sq : l.Comm r g f)
        {x : S.GeomPt} (t : x.Lift u) (a),
        F x (hl.germHet _ _ t a) =
          (hl.cone hr sq).germHet _ _ t (δEX (SFT.forget _) _ g e a)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
