module

public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Adding relations

Pointwise addition makes linear relations an additive commutative monoid,
used to encode matrices of relations via finite sums of their entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RelA

open scoped Ac
open bip

variable {C : Ac} [Abel C] {X Y Z : C}

instance : Zero (RelA X Y) := ⟨(0 : Mor X Y).asRel⟩

/-- Pointwise addition. -/
instance : Add (RelA X Y) where
  add R S := (lift (aid X) (aid X)).asRel ≫ᵣ R.prod S ≫ᵣ (desc (aid Y) (aid Y)).asRel

theorem zero_asRel : (0 : Mor X Y).asRel = 0 := rfl

@[simp] theorem zero_rel {x : El X} {y : El Y} :
    (0 : RelA X Y) x y ↔ y = 0 := by rw [← zero_asRel, asRel_rel, Mor.zero_apply, eq_comm]

theorem add_eq (R S : RelA X Y) :
    R + S = (lift (aid X) (aid X)).asRel ≫ᵣ R.prod S ≫ᵣ (desc (aid Y) (aid Y)).asRel := rfl

theorem add_rel {R S : RelA X Y} {x : El X} {y : El Y} :
    (R + S) x y ↔ ∃ y₁, R x y₁ ∧ ∃ y₂, S x y₂ ∧ y₁ + y₂ = y := by
  simp only [add_eq, seq_rel, asRel_rel, exists_eq_left', prod_rel, lift_apply, Mor.aid_apply,
    fst_pair, snd_pair, desc_apply]
  constructor
  · rintro ⟨p, ⟨h, h'⟩, he⟩
    exact ⟨_, h, _, h', he⟩
  · rintro ⟨y₁, h, y₂, h', rfl⟩
    exact ⟨pair y₁ y₂, by simp [h, h']⟩

instance : AddCommMonoid (RelA X Y) where
  add_assoc R S T := by
    ext
    simp only [add_rel]
    constructor
    · rintro ⟨_, ⟨_, h, _, h', rfl⟩, _, h'', rfl⟩
      exact ⟨_, h, _, ⟨_, h', _, h'', rfl⟩, (add_assoc ..).symm⟩
    · rintro ⟨_, h, _, ⟨_, h', _, h'', rfl⟩, rfl⟩
      exact ⟨_, ⟨_, h, _, h', rfl⟩, _, h'', add_assoc ..⟩
  zero_add R := by ext; simp [add_rel]
  add_zero R := by ext; simp [add_rel]
  add_comm R S := by
    ext
    rw [add_rel, add_rel]
    constructor <;> rintro ⟨_, h, _, h', rfl⟩ <;> exact ⟨_, h', _, h, add_comm ..⟩
  nsmul := nsmulRec

theorem add_asRel (f g : Mor X Y) :
    (f + g).asRel = f.asRel + g.asRel := by ext; simp [add_rel]

/-- Embed morphisms as relations. -/
def asRelHom (X Y : C) : Mor X Y →+ RelA X Y where
  toFun := Mor.asRel
  map_zero' := zero_asRel
  map_add' := add_asRel

theorem sum_asRel {ι : Type*} (s : Finset ι) (f : ι → Mor X Y) :
    (∑ i ∈ s, f i).asRel = ∑ i ∈ s, (f i).asRel := map_sum (asRelHom X Y) f s

theorem asRel_seq_add (f : Mor X Y) (R S : RelA Y Z) :
    f.asRel ≫ᵣ (R + S) = f.asRel ≫ᵣ R + f.asRel ≫ᵣ S := by
  ext; simp [add_rel, seq_rel]

theorem add_seq_asRel (R S : RelA X Y) (f : Mor Y Z) :
    (R + S) ≫ᵣ f.asRel = R ≫ᵣ f.asRel + S ≫ᵣ f.asRel := by
  ext
  simp only [seq_rel, add_rel, asRel_rel]
  constructor
  · rintro ⟨_, ⟨_, h, _, h', rfl⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, by simp⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
    exact ⟨_, ⟨_, h, _, h', rfl⟩, by simp⟩

@[simp] theorem asRel_seq_zero (f : Mor X Y) :
    f.asRel ≫ᵣ (0 : RelA Y Z) = 0 := by ext; simp [seq_rel]

@[simp] theorem zero_seq_asRel (f : Mor Y Z) :
    (0 : RelA X Y) ≫ᵣ f.asRel = 0 := by ext; simp [seq_rel, eq_comm]

theorem asRel_seq_sum {ι : Type*} (f : Mor X Y) (s : Finset ι) (r : ι → RelA Y Z) :
    f.asRel ≫ᵣ (∑ i ∈ s, r i) = ∑ i ∈ s, f.asRel ≫ᵣ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, asRel_seq_add, ih]

theorem sum_seq_asRel {ι : Type*} (s : Finset ι) (r : ι → RelA X Y) (f : Mor Y Z) :
    (∑ i ∈ s, r i) ≫ᵣ f.asRel = ∑ i ∈ s, r i ≫ᵣ f.asRel := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_seq_asRel, ih]

end OAI.NumberTheory.Langlands.RelA
