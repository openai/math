module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.United.LightUp

/-! # Eaves simultaneous comparison -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open _root_.CategoryTheory DG Pair.Illum Emission Supply PIT Licence FullTest

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop)

namespace Eaves
variable {P π} {p q : Joint P π}

abbrev Arr (p q : Joint P π) := MX P.M p.sheet.box q.sheet.box

abbrev eligible (f : Arr p q) :=
  P.bill.edict.program.Go false p.sheet q.sheet f

abbrev left (f : Arr p q) : p.left ⟶ q.left :=
  P.bill.edict.program.arrow _ _ f

abbrev right (f : Arr p q) : p.right ⟶ q.right :=
  (stock P π).book.arrow _ _ f

variable (P π)

structure Permits : Prop where
  allows (p : Sheet P.M.N Idle) : P.bill.edict.program.ok p → π p.box.use → (stock P π).OK p
  go {p q : Joint P π} (f : Arr p q) :
    eligible f → (stock P π).book.Go false p.sheet q.sheet f
  inverted {p q : Joint P π} (f : Arr p q) :
    eligible f →
    IsIso ((small P).test.gen.map (left f)) →
    IsIso ((studio P π).test.gen.map (right f))

variable {P s π}
variable {Y : Mint P.heart} {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}

structure Alignment (x : P.bill.studio.Sightline P.F.cone m Y) (w : P.Monitor s Y π z) where
  iso (p : Joint P π) : P.bill.studio.seen P.F.cone m Y p.left ≅ w.seen p.right
  gel (p : Joint P π) : (Gear.studio P.bill.studio P.F.cone m Y p.left).Gel (w.gear p.right) (iso p)
  pin (p : Joint P π) (j) (h : p.live j) :
    (iso p).hom.app (P.earned m j) ≫ (w.iso j p.right h).hom =
      (x.iso (P.key j) p.left h).hom
  square {p q : Joint P π} (f : Arr p q) : eligible f → ∀ A,
    ((P.bill.studio.sight P.F.cone m Y).obj A).map (left f) ≫ (iso q).hom.app A =
      (iso p).hom.app A ≫ ((w.view.h ⋙ (stock P π).test.observe Y.metal.C).obj A).map (right f)

end Eaves

open Eaves

/-- At a Port (Era) and policy.
All native arrow representatives on the overlap are also official.
For given evaluations we can choose comparison isomorphisms
on all common packets, natural in all such arrows. -/
structure Binder : Prop extends Permits P π where
  compares {Y : Mint P.heart} (y : Y.Good 1) {m : Seal.Mode} {e : P.Extension}
    (cert : e.Certified) {z : P.Sibling m e}
    (x : P.bill.studio.Sightline P.F.cone m Y) (w : P.Monitor s Y π z) :
    Nonempty (Alignment x w)

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
