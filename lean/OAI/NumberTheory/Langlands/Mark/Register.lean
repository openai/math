module

public import OAI.NumberTheory.Langlands.ReplicationAmbient
public import OAI.NumberTheory.Langlands.Mark.Exists
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Marker registers and finite labels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet
open scoped Pointwise

variable {s t : Set Wire}

theorem Place.isReg {A} (p : Place A) : IsReg p.wires := ⟨p.finite, p.marker⟩

namespace IsReg

theorem empty : IsReg ∅ := Place.unit.isReg

theorem union (hs : IsReg s) (ht : IsReg t) : IsReg (s ∪ t) :=
  ⟨hs.finite.union ht.finite, fun w h => h.elim (hs.marker w) (ht.marker w)⟩

theorem subset (hs : IsReg s) (h : t ⊆ s) : IsReg t :=
  ⟨hs.finite.subset h, fun w hw => hs.marker w (h hw)⟩

theorem smul (hs : IsReg s) (g : Sym) : IsReg (g • s) := by
  refine ⟨hs.finite.image _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hs.marker w hw

theorem local' (hs : IsReg s) : Local s := .of_finite hs.finite

theorem exists_place (hs : IsReg s) : ∃ A : Lab finiteKit, ∃ p : Place A, p.wires = s :=
  have := hs.finite.to_subtype
  ⟨Lab.ofFinite (Place.Alphabet s), Place.ofWires hs.finite hs.marker, rfl⟩

end IsReg

theorem Circuit.moves_marker (c : Circuit) : Moves {w | IsMarker w.tag} c := by
  have off (x y : Config) : Agree {w | IsMarker w.tag}ᶜ x y := by
    intro w hw
    have := subsingleton_alpha (t := w.tag) hw
    exact Subsingleton.elim ..
  refine ⟨fun x => off _ _, fun x y h => ?_⟩
  rw [h.eq (off x y)]
  exact .refl _ _

theorem Circuit.exists_reg (c : Circuit) : ∃ s, IsReg s ∧ Moves s c :=
  let ⟨_, f, hc⟩ := c.exists_moves
  ⟨_, ⟨f.inter_of_left _, fun _ hw => hw.2⟩, hc.inter c.moves_marker⟩

theorem Moves.exists_reg {c : Circuit} (h : Moves s c) :
    ∃ t ⊆ s, IsReg t ∧ Moves t c :=
  let ⟨_, ht, hc⟩ := c.exists_reg
  ⟨_, Set.inter_subset_left, ht.subset Set.inter_subset_right, h.inter hc⟩

end OAI.NumberTheory.Langlands.Mark
