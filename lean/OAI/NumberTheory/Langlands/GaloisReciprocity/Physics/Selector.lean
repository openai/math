module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortPi
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ori
public import Mathlib.Data.Matrix.Mul

/-!
# Registers to read or hide for pivots

The active register `A` has a port `p` for a tuple of hidden words `Y`. A
(single-wire) pivot for a row `r` is an experiment on `A×Z`, where `Z` is one
fresh word. In low orientation we read `Z+rY`. In high orientation we hide
the column `(r; 1)` (fix `Y−r Z` and spectators, cool `Z`). Also multi-wire
versions.

Here we specify ports for these experiments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Fwd

variable {A : Alphabet}

section shear
variable {Y Z : Alphabet} [AddCommGroup Y] [AddCommGroup Z]

/-- Pullback of the Z-projection over forward row encoding `(y,z) ↦ (y,z+f y)`. -/
def onRow (p : Port Y A) (f : Y → Z) : Port Z (A.prod Z) where
  get x := x.2 + f (p.get x.1)
  put x z := (x.1, z - f (p.get x.1))
  get_put _ _ := sub_add_cancel ..
  put_get x := by simp
  put_put _ _ _ := rfl

/-- Pullback of the Z-projection over forward column encoding `(y,z) ↦ (y−f z,z)`. -/
def onCol (p : Port Y A) (f : Z → Y) : Port Z (A.prod Z) where
  get x := x.2
  put x z := (p.put x.1 (p.get x.1 - f x.2 + f z), z)
  get_put _ _ := rfl
  put_get _ := by simp
  put_put _ _ _ := by simp

end shear

abbrev WordLab (W : Type) [Finite W] [Nonempty W] := Lab.ofFinite W

abbrev GroupLab (W : Type) [Finite W] [Nonempty W] (υ : Type) [Finite υ] :=
  Lab.fpi fun _ : υ ↦ WordLab W

variable {W : Type} [Finite W] [CommRing W]
variable {υ : Type} [Fintype υ] (p : Port (GroupLab W υ) A)
variable {ι : Type} [Fintype ι]

/-- One wire. To be read hot in low orientation, cold in high. -/
def wire (b : Ori) (r : υ → W) : Port (WordLab W) (A.prod (WordLab W)) :=
  match b with
  | .low => onRow p (fun y ↦ r ⬝ᵥ y)
  | .high => onCol p (fun z ↦ z • r)

/-- Joint stack. -/
def stackPort (b : Ori) (r : ι → υ → W) : Port (GroupLab W ι) (A.prod (GroupLab W ι)) :=
  match b with
  | .low => onRow p (fun y i ↦ r i ⬝ᵥ y)
  | .high => onCol p (fun z ↦ ∑ i, z i • r i)

@[simp] theorem get_wire_low (r : υ → W) (x : A.prod (WordLab W)) :
    (wire p .low r).get x = x.2 + r ⬝ᵥ p.get x.1 := rfl

@[simp] theorem put_wire_low (r : υ → W) (x : A.prod (WordLab W)) (z : W) :
    (wire p .low r).put x z = (x.1, z - r ⬝ᵥ p.get x.1) := rfl

@[simp] theorem get_wire_high (r : υ → W) (x : A.prod (WordLab W)) :
    (wire p .high r).get x = x.2 := rfl

@[simp] theorem put_wire_high (r : υ → W) (x : A.prod (WordLab W)) (z : W) :
    (wire p .high r).put x z = (p.put x.1 (p.get x.1 - x.2 • r + z • r), z) := rfl

@[simp] theorem wire_zero (b : Ori) : wire p b 0 = .right _ _ := by
  apply Port.ext
  cases b <;> simp

theorem wire_trans {B : Alphabet} (q : Port A B) (b : Ori) (r : υ → W) :
    wire (p.trans q) b r = (wire p b r).trans (q.prod (.refl _)) := by
  apply Port.ext
  cases b <;> simp

variable (r : ι → υ → W)

@[simp] theorem get_stackPort_low (x : A.prod (GroupLab W ι)) :
    (stackPort p .low r).get x = x.2 + (fun i ↦ r i ⬝ᵥ p.get x.1) := rfl

@[simp] theorem put_stackPort_low (x : A.prod (GroupLab W ι)) (z : ι → W) :
    (stackPort p .low r).put x z = (x.1, z - (fun i ↦ r i ⬝ᵥ p.get x.1)) := rfl

@[simp] theorem get_stackPort_high (x : A.prod (GroupLab W ι)) :
    (stackPort p .high r).get x = x.2 := rfl

@[simp] theorem put_stackPort_high (x : A.prod (GroupLab W ι)) (z : ι → W) :
    (stackPort p .high r).put x z =
      (p.put x.1 (p.get x.1 - ∑ i, x.2 i • r i + ∑ i, z i • r i), z) := rfl

@[simp] theorem stackPort_zero (b : Ori) :
    stackPort p b (0 : ι → υ → W) = .right _ _ := by
  apply Port.ext
  cases b <;> simp
  intro x a
  change (x.1, a - 0) = _
  rw [sub_zero]

theorem stackPort_trans {B : Alphabet} (q : Port A B) (b : Ori) :
    stackPort (p.trans q) b r = (stackPort p b r).trans (q.prod (.refl _)) := by
  apply Port.ext
  cases b <;> simp

abbrev wireCoord (W : Type) [Finite W] [Nonempty W] (i : ι) :
    Port (WordLab W) (GroupLab W ι) := .coord (fun _ ↦ WordLab W) i

abbrev plug {U V : Alphabet} (A : Alphabet) (q : Port U V) :
    Port (A.prod U) (A.prod V) := (Port.refl A).prod q

theorem coord_stackPort (b : Ori) (i : ι) :
    (wireCoord W i).trans (stackPort p b r) =
      (wire p b (r i)).trans (plug A (wireCoord W i)) := by
  apply Port.ext
  intro x z
  cases b with
  | low =>
    simp [plug, wireCoord]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h]
  | high =>
    simp [plug, wireCoord]
    congr 2
    rw [sub_add, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp

@[simp] theorem plug_refl (A U : Alphabet) : plug A (.refl U) = .refl _ := rfl

theorem plug_trans {U V T : Alphabet} (A : Alphabet) (q : Port U V) (q' : Port V T) :
    plug A (q.trans q') = (plug A q).trans (plug A q') := rfl

abbrev wireSelect (W : Type) [Finite W] [Nonempty W] {κ : Type} [Finite κ] (e : κ ↪ ι) :
    Port (GroupLab W κ) (GroupLab W ι) := .select (fun _ ↦ WordLab W) e

theorem select_stackPort {κ : Type} [Fintype κ] (b : Ori) (e : κ ↪ ι) :
    (wireSelect W e).trans (stackPort p b r) =
      (stackPort p b (r ∘ e)).trans (plug A (wireSelect W e)) := by
  apply Port.ext_coord
  intro i
  rw [← Port.trans_assoc, Port.coord_select_const, coord_stackPort, ← Port.trans_assoc _
    (stackPort _ _ _), coord_stackPort, Port.trans_assoc, ← plug_trans,
    Port.coord_select_const]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
