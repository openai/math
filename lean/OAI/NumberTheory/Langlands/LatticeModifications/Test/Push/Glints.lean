module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

/-!
# Glint of a mark on probe representations

`Push.recognizes` with chosen comparison and naturality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

open DG _root_.CategoryTheory

variable {ι : Type} {S : Test ι} (m : S.Push)

structure Glint (f : S.Packet ⥤ S.Packet) (s : 𝟭 _ ⟶ f) where
  iso : S.gen ⋙ m.core.h ≅ f ⋙ S.gen
  forward (p) : m.core.arrow (S.gen.obj p) ≫ iso.hom.app p = S.gen.map (s.app p)

lemma has_glint [PushLaw] : Nonempty (m.Glint m.move.f m.s) :=
  let ⟨i,h⟩ := m.core_on; ⟨⟨i,h⟩⟩

namespace Glint

variable {m} {f} {s : 𝟭 _ ⟶ f} (g : m.Glint f s) {C : DGCat.{0}}

/-- Mark seen at probe p translated by another variable. -/
@[implicit_reducible]
def sign (X : (S.Rep C).Obj) :
    (S.observe C).obj ((m.mark C).obj X) ≅ f ⋙ (S.observe C).obj X :=
  NatIso.ofComponents (fun p => X.h.mapIso (g.iso.app p)) (by
    intro p q a
    change (X.comp m.core.T).h.map _ ≫ _ = _
    rw [DGCat.Obj.comp_h_map]
    exact (X.h.map_comp ..).symm.trans
      ((congrArg X.h.map (g.iso.hom.naturality a)).trans (X.h.map_comp ..)))

theorem natural {X Y : (S.Rep C).Obj} (x : X ⟶ Y) (p) :
    ((S.observe C).map ((m.mark C).h.map x)).app p ≫ (g.sign Y).hom.app p =
      (g.sign X).hom.app p ≫ ((S.observe C).map x).app (f.obj p) := by
  change atV (m.core.T.pre C |>.enh.h.map x) (S.gen.obj p) ≫ _ = _
  rw [Strict.enh_h_map,atV_pre]
  exact (atV_nat x (g.iso.hom.app p)).symm

theorem raster {X Y : (S.Rep C).Obj} (x : X ⟶ Y) (p) :
    ((S.observe C).map x).app p = atV x (S.gen.obj p) := rfl

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false in
theorem curtain [PushLaw] (X : (S.Rep C).Obj) (p) :
    ((S.observe C).map ((m.mark C).arrow X)).app p =
      X.h.map (m.core.arrow (S.gen.obj p)) := by
    have e : @Eq (X ⟶ X.comp m.core.T) ((m.mark C).arrow X)
        (eqToHom (DGCat.Obj.comp_eta X).symm ≫ postMap X m.core.s) := m.arrow_mark C X
    have k := congrArg (fun f : X ⟶ X.comp m.core.T => atV f (S.gen.obj p)) e
    rw [atV_comp,atV_eqToHom,atV_postMap] at k
    rw [raster]
    refine Eq.trans k ?_
    exact Category.id_comp _

set_option backward.isDefEq.lazyProjDelta false in
theorem mark [PushLaw] (X : (S.Rep C).Obj) (p) :
    ((S.observe C).map ((m.mark C).arrow X)).app p ≫ (g.sign X).hom.app p =
      ((S.observe C).obj X).map (s.app p) := by
  rw [curtain]
  exact (X.h.map_comp ..).symm.trans (congrArg X.h.map (g.forward p))

/-- Return leg specification for a comparison, only used for scalars. -/
def Returns (η : f ⟶ 𝟭 _) (e : (m.mark C).T ≅ (S.Rep C).eta) : Prop :=
  ∀ X p, ((S.observe C).map (atV e.hom X)).app p =
    X.h.map (g.iso.hom.app p ≫ S.gen.map (η.app p))

theorem unmark {η} {e : (m.mark C).T ≅ (S.Rep C).eta} (h : g.Returns η e) (X p) :
    ((S.observe C).map (atV e.hom X)).app p =
      (g.sign X).hom.app p ≫ ((S.observe C).obj X).map (η.app p) :=
  (h X p).trans (X.h.map_comp ..)

end Glint
end OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
