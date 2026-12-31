module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Instrument
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Patterns

An offset pattern is a function of active words added to selected
auxiliary wires, or a function of selected wires subtracted from
active words. It defines the corresponding wire port on the core.
For high orientation also exhibit an additive alphabet for a hot
read complementary to the resulting wire-port cold tag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open EN Fwd

abbrev Core (W : Type) [Finite W] [Nonempty W] (υ ι : Type) [Fintype υ] [Fintype ι] :=
  (GroupLab W υ).prod (Aux W ι)

structure Pattern (W υ n : Type) where
  low : (υ → W) → n → W
  high : (n → W) → υ → W

namespace Pattern

variable {W : Type} [Finite W] [CommRing W]
  {υ ι n : Type} [Fintype υ] [Fintype ι] [Fintype n]

variable (P : Pattern W υ n)

def port (b : Ori) :
    Port (GroupLab W n) ((GroupLab W υ).prod (GroupLab W n)) :=
  match b with
  | .low => onRow (.refl _) P.low
  | .high => onCol (.refl _) P.high

def main (b : Ori) (e : n ↪ ι) :
    Port (GroupLab W n) (Core W υ ι) :=
  (P.port b).trans (plug _ (bank W e))


variable (e : n ↪ ι)

abbrev Rest := {i // i ∉ Set.range e}

abbrev Leftover (W υ ι : Type) {n : Type} (e : n ↪ ι) :=
  (υ → W) × (Rest e → W) × (ι → W)

@[simp] theorem get_bank (a : Aux W ι) (j : n) :
    (bank W e).get a j = a.1 (e j) := by
  simp [bank, wireSelect]

theorem get_low (x : Core W υ ι) (j : n) :
    (P.main .low e).get x j = x.2.1 (e j) + P.low x.1 j := by
  change (bank W e).get x.2 j + _ = _
  rw [get_bank]
  rfl

def spill : (Core W υ ι).Gate (Core W υ ι) :=
  ⟨{ toFun x := (x.1 - P.high ((bank W e).get x.2), x.2)
     invFun x := (x.1 + P.high ((bank W e).get x.2), x.2)
     left_inv x := by simp
     right_inv x := by simp }, trivial⟩

def back : Port (WordLab (Leftover W υ ι e)) (Core W υ ι) :=
  let f : Rest e ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let rest := Port.select (fun _ ↦ WordLab W) f
  ((Port.refl _).prod (rest.prod (.refl _))).trans (P.spill e).symm.port

theorem get_back (x : Core W υ ι) :
    (P.back e).get x =
      (x.1 - P.high ((bank W e).get x.2), fun i : Rest e ↦ x.2.1 i.val, x.2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
  simp [back]
  rfl

private theorem orbit_bank (x y : Aux W ι) :
    (bank W e).Orbit x y ↔ x.2 = y.2 ∧ (∀ i : Rest e, x.1 i.val = y.1 i.val) := by
  rw [bank, Port.orbit_trans, Port.orbit_left, Port.get_left, Port.get_left]
  refine and_congr_right (fun _ ↦ ?_)
  unfold Port.Orbit wireSelect
  constructor
  · intro h i
    rw [← h, Port.put_select_of_notMem _ _ i.property]
  · intro h
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp
    rw [Port.put_select_of_notMem _ _ hi]
    exact h ⟨_,hi⟩

theorem back_iff (x y : Core W υ ι) :
    (P.back e).get x = (P.back e).get y ↔ (P.main .high e).Orbit x y := by
  rw [get_back, get_back, main, plug, Port.orbit_trans, Port.orbit_prod, orbit_bank,
    and_iff_right (Port.orbit_refl ..), Port.get_prod, Port.get_prod, Port.get_refl, Port.get_refl,
    Prod.mk.injEq, Prod.mk.injEq]

  rw [and_comm, @and_comm _ (x.2.2 = y.2.2)]
  refine and_congr (and_congr Iff.rfl funext_iff) ?_
  rw [Port.Orbit]
  change _ ↔ (x.1 - P.high ((bank W e).get x.2) + P.high ((bank W e).get y.2), (bank W e).get y.2) = (y.1,(bank W e).get y.2)
  rw [Prod.mk.injEq, ← eq_sub_iff_add_eq, and_iff_left rfl]

@[simp] theorem put_low (x : Core W υ ι) (u : n → W) :
    (P.main .low e).put x u = (x.1, (bank W e).put x.2 (u - P.low x.1)) := rfl

@[simp] theorem put_high (x : Core W υ ι) (u : n → W) :
    (P.main .high e).put x u =
      (x.1 - P.high ((bank W e).get x.2) + P.high u, (bank W e).put x.2 u) := rfl

theorem main_apart (P' : Pattern W υ n) (b : Ori) (f : n ↪ ι)
    (h : ∀ j k, e j ≠ f k) :
    (P.main b e).Apart (P'.main b f) := by
  have a : (bank W e).Apart (bank W f) := by
    refine Port.Apart.post ?_ _
    intro x u v
    unfold wireSelect
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      have hf : e j ∉ Set.range f := by rintro ⟨k,hk⟩; exact h j k hk.symm
      rw [Port.put_select, Port.put_select_of_notMem _ _ hf, Port.put_select]
    rw [Port.put_select_of_notMem _ _ hi]
    by_cases hf : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hf
      simp
    rw [Port.put_select_of_notMem _ _ hf, Port.put_select_of_notMem _ _ hf,
      Port.put_select_of_notMem _ _ hi]
  intro x u v
  cases b
  · simp only [put_low]
    exact Prod.ext rfl (a ..)
  · simp only [put_high, a.get, a.symm.get]
    refine Prod.ext ?_ (a ..)
    dsimp
    abel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pattern
