module

public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Counting via the characters of a finite kernel

Suppose `f : A → B` is a homomorphism with finite kernel and `(s_i)_i` a family of nowhere
vanishing eigenfunctions for translation by the kernel. If no ratio `s_i/s_j` (for `i ≠ j`)
descends to `B`, the size of the family is at most that of the kernel.
-/

public section

namespace SAV

lemma card_le_card_ker_of_separated {A B K I : Type*}
    [AddCommGroup A] [AddCommGroup B] [Field K]
    (f : A →+ B) (hf : Finite f.ker) (s : I → A → K)
    (hne : ∀ i x, s i x ≠ 0)
    (h : ∀ i x y, f y = 0 → s i (x + y) / s i x = s i y / s i 0)
    (hsep : ∀ i j (t : B → K), t ∘ f = s i / s j → i = j) :
    Finite I ∧ Nat.card I ≤ Nat.card f.ker := by
  let χ : I → Multiplicative f.ker →* K := fun i ↦
    { toFun := fun x ↦ s i x.toAdd.val / s i 0
      map_one' := div_self (hne _ _)
      map_mul' := fun x y ↦ by
        change s i (x.toAdd.val + y.toAdd.val) / s i 0 = _
        rw [mul_comm, ← h i _ _ y.toAdd.property, div_mul_div_cancel₀ (hne _ _)] }
  have hinj : Function.Injective χ := by
    intro i j e
    have : Function.FactorsThrough (s i / s j) f := by
      intro x y hxy
      have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hz' : s i x / s i y = s j x / s j y := by
        have hei := h i y _ hz
        have hej := h j y _ hz
        rw [add_sub_cancel] at hei hej
        rw [hei, hej]
        exact DFunLike.congr_fun e (.ofAdd ⟨x - y, hz⟩)
      change s i x / s j x = s i y / s j y
      rw [div_eq_div_iff (hne _ _) (hne _ _)] at hz' ⊢
      exact hz'.trans (mul_comm _ _)
    obtain ⟨t, ht⟩ := (Function.factorsThrough_iff _).mp this
    exact hsep i j t ht.symm
  have hli : LinearIndependent K (fun i (x : f.ker) ↦ χ i (.ofAdd x)) :=
    (linearIndependent_monoidHom _ _).comp χ hinj
  have : Finite I := hli.finite
  refine ⟨this, ?_⟩
  cases nonempty_fintype I
  cases nonempty_fintype f.ker
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
    using hli.fintype_card_le_finrank

end SAV
