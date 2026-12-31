module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Multi-digit markers: arithmetic input

We use literal uniform finite residue digits. In the application `R` is one
precision and `S` uses D times the precision; `enc` is digitization by powers of a
fixed uniformizer block, indexing most arithmetically significant (residue) digit
first.

`DigitPack` isolates the no-carry rule needed for the static marker identity:
at a given digit, differences transform linearly if all coordinates matched in
earlier digits. `DualOK` says orthogonal modules have the expected size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

/-- Column annihilator of row module. -/
def orth (A : Submodule R (ι → R)) : Submodule R (ι → R) where
  carrier := {z | ∀ x ∈ A, x ⬝ᵥ z = 0}
  add_mem' hx hy v hv := by rw [dotProduct_add, hx _ hv, hy _ hv, add_zero]
  zero_mem' _ _ := dotProduct_zero _
  smul_mem' r _ hx v hv := by rw [dotProduct_smul, hx _ hv, smul_zero]

lemma mem_orth (A : Submodule R (ι → R)) (z) :
    z ∈ orth A ↔ ∀ x ∈ A, x ⬝ᵥ z = 0 := Iff.rfl

/-- Duality condition. -/
structure DualOK (R : Type) [CommRing R] : Prop where
  card {ι : Type} [Fintype ι] (A : Submodule R (ι → R)) :
    Nat.card A * Nat.card (orth A) = Nat.card (ι → R)

/-- D-digit finite precision extension. -/
structure DigitPack (R : Type) [CommRing R] where
  S : Type
  [ring : CommRing S]
  [finite : Finite S]
  D : ℕ
  pos : 0 < D
  enc : S ≃ (Fin D → R)
  enc_zero : enc 0 = 0
  red : S →+* R
  red_eq (x) : red x = enc x ⟨0, pos⟩
  /-- At any digit with earlier digits matching, differences transform linearly. -/
  linear {ι : Type} [Fintype ι] (x y v : ι → S) (j : Fin D)
    (h : ∀ i l, l < j → enc (x i) l = enc (y i) l) :
    enc (v ⬝ᵥ x) j - enc (v ⬝ᵥ y) j =
      (fun i => red (v i)) ⬝ᵥ (fun i => enc (x i) j - enc (y i) j)

attribute [instance] DigitPack.ring DigitPack.finite

namespace DigitPack
variable (g : DigitPack R)

theorem card : Nat.card g.S = Nat.card R ^ g.D := by
  rw [Nat.card_congr g.enc, Nat.card_fun, Nat.card_fin]

theorem red_surj : Function.Surjective g.red := by
  intro y
  exact ⟨g.enc.symm (fun _ => y), by rw [red_eq, Equiv.apply_symm_apply]⟩

end DigitPack

namespace DualOK
variable [Finite R]

theorem invol (h : DualOK R) (A : Submodule R (ι → R)) : orth (orth A) = A := by
  classical
  let := Fintype.ofFinite R
  symm
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_card_le
  · intro x hx y hy
    rw [dotProduct_comm]
    exact hy x hx
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card (orth (orth A)) ≤ Nat.card A
    exact Nat.le_of_mul_le_mul_left (by rw [h.card, ← h.card A, mul_comm])
      (Nat.card_pos (α := orth A))

/-- Orthogonal order anti-isomorphism. -/
def dual (h : DualOK R) : Submodule R (ι → R) ≃o (Submodule R (ι → R))ᵒᵈ := by
  have anti : Antitone (orth (R := R) (ι := ι)) :=
    fun _ _ h _ hx y hy => hx y (h hy)
  exact
    { toFun := orth
      invFun := orth
      left_inv := h.invol
      right_inv := h.invol
      map_rel_iff' := fun {A B} =>
        ⟨fun v => by rw [← h.invol A, ← h.invol B]; exact anti v, fun v => anti v⟩ }

end DualOK
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
