module

public import OAI.NumberTheory.Langlands.Recording.WireCost

/-!
# Independent repetitions of bit permutation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {S : Type*} [Finite S] {X : S → C} (F : Score (Sb (bipro X)))
  {I : Type*}

private def slabs {K : Type*} (A : Set K) (π : Perm I) : Perm (I × K) := by
  classical
  exact {
    toFun x := if x.2 ∈ A then (π x.1,x.2) else x
    invFun x := if x.2 ∈ A then (π.symm x.1,x.2) else x
    left_inv x := by by_cases h : x.2 ∈ A <;> simp [h]
    right_inv x := by by_cases h : x.2 ∈ A <;> simp [h]
  }

variable [Finite I]

theorem bitCost_repeat (hf : F.L2) (p : S → Perm I) (K : Type*) [Finite K] :
    bitCost F (fun s => (p s).prodCongr (Equiv.refl K)) ≤ Nat.card K * bitCost F p := by
  classical
  let := Fintype.ofFinite K
  suffices aux : ∀ A : Finset K,
      bitCost F (fun s => slabs (A : Set K) (p s)) ≤ A.card * bitCost F p by
    have h : ∀ π : Perm I, slabs (↑(Finset.univ : Finset K)) π =
        π.prodCongr (Equiv.refl K) := by
      intro π
      apply Equiv.ext
      simp [slabs]
    simpa only [h, Finset.card_univ, Nat.card_eq_fintype_card] using aux Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have h : ∀ π : Perm I, slabs (∅ : Set K) π = Equiv.refl _ := by
      intro π; apply Equiv.ext; simp [slabs]
    simp [h]
  | @insert k A hk ih =>
    have h (π : Perm I) :
        slabs (insert k (A : Set K)) π = slabs (A : Set K) π * slabs {k} π := by
      apply Equiv.ext
      rintro ⟨i,a⟩
      by_cases ha : a = k <;> simp [slabs, ha, hk]
    simp only [Finset.coe_insert, h, Finset.card_insert_of_notMem hk, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    refine (bitCost_mul F hf _ _).trans (add_le_add ih (le_of_eq ?_))
    let e : I × K ≃ (I × {a : K // a ≠ k}) ⊕ I :=
      { toFun := fun (i,a) => if h : a=k then .inr i else .inl (i,⟨a,h⟩)
        invFun := Sum.elim (fun x => (x.1,x.2.1)) (fun i => (i,k))
        left_inv := by rintro ⟨i,a⟩; by_cases h : a=k <;> simp [h]
        right_inv := by
          rintro (⟨i,⟨a,h⟩⟩|i)
          · simp [h]
          · simp }
    apply bitCost_sub F _ _ e
    rintro s ⟨i,a⟩
    by_cases h : a=k <;> simp [e,slabs,h]

omit [Finite I] in
theorem EventLoss.repeatK {F : Score (Sb (bipro X))} {p : S → Perm I} {L : ℝ}
    (h : EventLoss F p L) (K : Type*) :
    EventLoss F (fun s => (p s).prodCongr (Equiv.refl K)) L := by
  classical
  rintro ⟨i,k⟩ ⟨j,l⟩ t x hx
  by_cases hkl : k = l
  · convert h i j t hx using 1
    exact bipro.el_ext (fun _ => by simp [proj_event,hkl])
  · convert (F.ge t).zero_mem using 1
    exact bipro.el_ext (fun _ => by simp [proj_event,hkl])

end OAI.NumberTheory.Langlands.Recording
