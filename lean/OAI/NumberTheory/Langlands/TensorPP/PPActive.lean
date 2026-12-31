module

public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.MapWire

/-!
# The active action on wire arrows

When predicates are subobjects, cylinder operations induce whiskering on
arrows by transport of graphs. Multi-wiring on disjoint legs need not commute.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

universe u

variable {C D : Ac.{u}} [Tensor C] [Abel D] {F : AF C D}
  (T : TensorPP F.pp.toRawPP) {X X' Y Y' : C}

def cylWireHom (Y : C) : F.pp.Hom ((tRight Y).seq F).pp :=
  T.cylHom Y

/-- Typed wrapper for `T.cyl`. -/
def cylSb (Y : C) (p : Sb (F X)) : Sb (F (X ⊗ₒ Y)) :=
  T.cyl Y p

theorem cylWireHom_natural (f : Mor (F X) (F X')) (g : Mor Y Y') :
    (T.cylWireHom Y).mapWire f ≫ₐ F.map (X' ◁ₐ g) =
    F.map (X ◁ₐ g) ≫ₐ (T.cylWireHom Y').mapWire f := by
  let t : AT ((tRight Y).seq F) ((tRight Y').seq F) :=
    ⟨fun Z => F.map (Z ◁ₐ g), by
      intro Z Z' h
      change F.map (h ▷ₐ Y) ≫ₐ _ = _ ≫ₐ F.map (h ▷ₐ Y')
      rw [← F.map_seq, ← F.map_seq, wr_seq_wl, wl_seq_wr]⟩
  refine t.natural_of_graph ?_
  rw [← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
  exact T.cyl_nat g (F.graphSb f)

theorem cylWireHom_unit (f : Mor (F X) (F X')) :
    (T.cylWireHom (tUnit C)).mapWire f ≫ₐ F.map (tRUnit X').hom =
    F.map (tRUnit X).hom ≫ₐ f := by
  let t : AT ((tRight (tUnit C)).seq F) F :=
    ⟨fun Z => F.map (tRUnit Z).hom, by
      intro Z Z' h
      change F.map (h ▷ₐ tUnit C) ≫ₐ _ = _
      rw [← F.map_seq, ← F.map_seq, tRUnit_nat]⟩
  refine t.natural_of_graph ?_
  rw [← RawPP.Hom.wireSb_graph]
  exact (T.cyl_unit (F.graphSb f)).le

theorem cylWireHom_assoc (f : Mor (F X) (F X')) (Y Z : C) :
    (T.cylWireHom Z).mapWire (X := X ⊗ₒ Y) (Y := X' ⊗ₒ Y)
      ((T.cylWireHom Y).mapWire f) ≫ₐ F.map (tAssoc X' Y Z).hom =
    F.map (tAssoc X Y Z).hom ≫ₐ (T.cylWireHom (Y ⊗ₒ Z)).mapWire f := by
  let t : AT ((tRight Y).seq ((tRight Z).seq F)) ((tRight (Y ⊗ₒ Z)).seq F) :=
    ⟨fun W => F.map (tAssoc W Y Z).hom, by
      intro W W' h
      change F.map ((h ▷ₐ Y) ▷ₐ Z) ≫ₐ _ = _ ≫ₐ F.map (h ▷ₐ (Y ⊗ₒ Z))
      rw [← F.map_seq, ← F.map_seq, tAssoc_nat, tMap_aid]⟩
  refine t.natural_of_graph ?_
  rw [← RawPP.Hom.wireSb_graph_seq, ← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
  exact (T.cyl_assoc (F.graphSb f) Y Z).le

/-- Cylinder action on active arrows. -/
def active : Active F where
  wr f Y := (T.cylWireHom Y).mapWire f
  wr_seq f g Y := (T.cylWireHom Y).mapWire_seq f g
  wr_add f g Y := (T.cylWireHom Y).mapWire_add f g
  wr_passive f Y := (T.cylWireHom Y).mapWire_map f
  wr_natural := T.cylWireHom_natural
  wr_unit := T.cylWireHom_unit
  wr_assoc := T.cylWireHom_assoc

theorem cyl_graph (f : Mor (F X) (F X')) (Y : C) :
    T.cylSb Y (F.graphSb f) = ((tRight Y).seq F).graphSb (T.active.wr f Y) :=
  (T.cylWireHom Y).wireSb_graph f

theorem cyl_push (f : Mor (F X) (F X')) (Y : C) (p : Sb (F X)) :
    T.cylSb Y (f.push p) = (T.active.wr f Y).push (T.cylSb Y p) :=
  (T.cylWireHom Y).wireSb_push f p

theorem cyl_pull (f : Mor (F X) (F X')) (Y : C) (p : Sb (F X')) :
    T.cylSb Y (f.pull p) = (T.active.wr f Y).pull (T.cylSb Y p) :=
  (T.cylWireHom Y).wireSb_pull f p

end OAI.NumberTheory.Langlands.TensorPP
