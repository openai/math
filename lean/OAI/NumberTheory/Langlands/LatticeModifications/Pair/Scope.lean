module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Mist
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Sees

/-!
# Positive grid localization theorem (statement)

Input: a family of enhanced categories with a projecting screen of
a fixed format, and an ultrafilter gauge `g` (arbitrary unit scales).
Base categories are localized by `g.fog`, giving `g.world`;
coefficient categories by `g.mist`, giving `g.space`.

`Scope` specifies a limiting screen, `Scope.Sound` specifies full
recognition in that limit, the reading of componentwise cuts over
a whole interval, and the *strong* tightness assertion on positives
(tails negligible even for unbounded mass).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG _root_.CategoryTheory
open scoped Ac

variable {s : Format}
variable {I : Type} (g : Gauge I)
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C)
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]

variable [Serre.Available.{0}]

/-- Comparison for an observation localized from a family. -/
structure Collect (F : ∀ i, AF (C i).triCat.ac (E i))
    (V : AF (g.world P).ac (g.space E)) where
  app (X : (g.fog P).pre.Obj) :
    IsoA (V.sample ((g.fog P).ob X))
      (g.obj fun i => (F i).sample (X.val i))
  natural {X Y : (g.fog P).pre.Obj} (f : X ⟶ Y) :
    V.onTri ((g.fog P).q.h.map f) ≫ₐ (app _).hom =
      (app _).hom ≫ₐ g.arrow (fun i => (F i).onTri (((g.fog P).eval i).h.map f))

structure Scope (R : ∀ i, Screen s (C i).triCat (E i)) where
  screen : Screen s (g.world P) (g.space E)
  compare (l) : Collect g P (fun i => (R i).view l) (screen.view l)
  edge (X : (g.fog P).pre.Obj) (t k) :
    (screen.edge t k).app _ ≫ₐ ((compare _).app X).hom =
      ((compare _).app X).hom ≫ₐ
        g.arrow (fun i => ((R i).edge t k).app ((C i).triCat.pack (X.val i)))

namespace Scope

variable {g} {P} {R : ∀ i, Screen s (C i).triCat (E i)} (S : Scope g P R)

structure Sound : Prop where
  sees : S.screen.Sees
  narrow {Y : g.world P} : S.screen.Pos Y → g.Range P (-1/8) (1/8) Y
  tails (X : (g.fog P).pre.Obj) : S.screen.Pos ((g.fog P).ob X) →
    g.bar (fun i => (P i).mass ((P i).upper (1/8) (X.val i))) = 0 ∧
    g.bar (fun i => (P i).mass ((P i).lower (-1/8) (X.val i))) = 0
  mass {Y : g.world P} : S.screen.Pos Y →
    g.mass P Y ≤ (1/250) * g.cost E ((S.screen.view s.box).sample Y)
  cut (H X L : (g.fog P).pre.Obj) {a : ℝ} :
    a ∈ Set.Icc (5/100) (95/100) →
    (∀ i, (P i).IsCut a (H.val i) (X.val i) (L.val i)) →
    S.screen.Ready ((g.fog P).ob X) →
    S.screen.Up 1 ((g.fog P).ob H) ∧ S.screen.Pos ((g.fog P).ob L)

end Scope

class ScopeAPI [Serre.Available.{0}] : Prop where
  clear {I : Type} (g : Gauge I)
    {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C) :
      g.Clear P
  scope {s : Format} {I : Type} (g : Gauge I)
    {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C)
    {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
    (R : ∀ i, Screen s (C i).triCat (E i)) :
      (∀ i, (R i).Projects (P i)) →
        ∃ S : Scope g P R, S.Sound

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
