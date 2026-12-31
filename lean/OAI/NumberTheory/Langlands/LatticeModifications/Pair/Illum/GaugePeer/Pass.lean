module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Binder

/-! # A switch step through Eaves -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer

open _root_.CategoryTheory DG Emission Supply PIT PIT.Upper FullTest Touchdown

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable (g : StarFinder f U F m c)
local notation "X" => f.bare U F m c
local notation "P" => port f U F m

open Bonus.Port.Eaves
variable {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
variable {t : (port f U F m).Extension} {z : (port f U F m).Sibling c t}
  (w : (port f U F m).Monitor s (ink g) π z)

local notation "T" => FullTest.Stock.test (stock (P) π)

/-- Evaluation isomorphism induced by a tester iso on the official side. -/
def alongside {p q : (T).Packet} (e : (T).gen.obj p ≅ (T).gen.obj q) :
    w.seen p ≅ w.seen q :=
  Functor.isoWhiskerLeft w.view.h ((underlying (T).T (ink g).metal.C).flip.mapIso e)

variable (B : (port f U F m).Binder s π)

abbrev both (p : (X).Token) (h : π (addr p)) : Joint (P) π :=
  ⟨p.val,p.ok,B.allows _ p.ok h⟩

/-- Transfer at any native zigzag edge (in fact, at any eligible pair of packets). -/
theorem step (k : Alignment (sight g) w) {p q : (X).Token}
    (hp : π (addr p)) (hq : π (addr q))
    (M : Arr (both B p hp) (both B q hq)) (go : eligible M)
    (e : imageAt p ≅ imageAt q) (he : e.hom = (X).test.gen.map (left M)) :
    (stock (P) π).book.Go false p.val q.val M ∧
    ∃ d : (T).gen.obj (both B p hp).right ≅ (T).gen.obj (both B q hq).right,
      d.hom = (T).gen.map (right M) ∧
      g.focus.distance e ≪≫ k.iso (both B q hq) =
        k.iso (both B p hp) ≪≫ alongside g w d := by
  have l : IsIso ((X).test.gen.map (left M)) := by rw [← he]; infer_instance
  have : IsIso ((T).gen.map (right M)) := B.inverted M go l
  refine ⟨B.go M go, asIso ((T).gen.map (right M)),rfl,?_⟩
  ext A
  change (((underlying _ _).obj (g.focus.gauge.look.h.obj A)).map e.hom) ≫ _ = _
  rw [he]
  exact k.square M go A

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer
