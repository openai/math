module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star

/-!
# Rename whole palettes together
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {Leg I J : Type} {c : ClockData Leg} {u : UFrame I} {v : UFrame J}

namespace Ramp

/-- Move a name to the right by `n` (preserving slot). -/
def push (n : ℕ) : Col ↪ Col where
  toFun a := (a.1, a.2 + n)
  inj' := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)

/-- Relabel an entire ramp by moving the names to the right by `n`. -/
def rename (x : Ramp c I) (n : ℕ) : Ramp c I where
  shape := x.shape.map (push n)
  colors i a := x.colors i (a.1, a.2 - n)

variable {x y : Ramp c I}

@[simp] lemma rename_shape (n) : (x.rename n).shape = x.shape.map (push n) := rfl

@[simp] lemma rename_colors (n i a) : (x.rename n).colors i (push n a) = x.colors i a := by
  change x.colors i (a.1, a.2 + n - n) = _
  rw [Nat.add_sub_cancel]

@[simp] lemma rename_col (n a) : (x.rename n).col (push n a) = x.col a :=
  funext fun _ => rename_colors ..

lemma LE.rename {l : Filter I} (h : LE l x y) (n) : LE l (x.rename n) (y.rename n) := by
  refine ⟨Finset.map_subset_map.mpr h.sub, ?_⟩
  filter_upwards [h.eq] with i hi a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  rw [rename_colors, rename_colors]
  exact hi b hb

variable {P : (I → c.Color) → Prop}

lemma All.rename (h : x.All P) (n) : (x.rename n).All P := by
  intro _ ha
  obtain ⟨a, hb, rfl⟩ := Finset.mem_map.mp ha
  rw [rename_col]
  exact h _ hb

lemma rename_slots (n) : (x.rename n).shape.slots = x.shape.slots := by
  rw [rename_shape, Face.slots, Finset.map_eq_image, Finset.image_image]
  rfl

lemma rename_disjoint (x : Ramp c I) (F : Face) :
    ∃ n, Disjoint (x.rename n).shape F := by
  refine ⟨F.sup Prod.snd + 1, Finset.disjoint_left.mpr ?_⟩
  intro _ ha h
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
  have : a.2 + (F.sup Prod.snd + 1) ≤ F.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
  omega

variable [Fintype Leg] {slot : ℕ}

lemma Stars.rename (h : x.Stars u slot) (n) : (x.rename n).Stars u slot := by
  obtain ⟨s, t, h⟩ := h
  let name : Option c.Jump ↪ ℕ :=
    ⟨fun k => s.name k + n, fun _ _ e => s.name.injective (Nat.add_right_cancel e)⟩
  let z : c.Star := { s with name }
  have hf : ∀ a ∈ z.face slot, ∃ k, a = push n (slot, s.name k) := by
    intro a ha
    obtain ⟨hs, hn⟩ := z.mem_face.mp ha
    obtain ⟨k, hk⟩ := z.mem_names.mp hn
    exact ⟨k, Prod.ext hs hk.symm⟩
  refine ⟨z, t, LE.trans ⟨?_, ?_⟩ (h.rename n)⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := hf _ ha
    exact Finset.mem_map.mpr ⟨_, s.name_mem_face .., rfl⟩
  · refine .of_forall fun i a ha => ?_
    obtain ⟨k, rfl⟩ := hf _ ha
    rw [rename_colors]
    change z.nameColor _ (z.name k) = s.nameColor _ (s.name k)
    rw [z.nameColor_name, s.nameColor_name]
    cases k <;> rfl

lemma Pal.rename (h : x.Pal u slot P) (n) : (x.rename n).Pal u slot P :=
  ⟨(rename_slots _).trans h.slots, h.stars.rename n, h.all.rename n⟩

end Ramp

abbrev Palette.rename (x : Palette c u) (n : ℕ) : Palette c u :=
  (x.toRamp.rename n).palette u

end OAI.NumberTheory.Langlands.LatticeModifications
