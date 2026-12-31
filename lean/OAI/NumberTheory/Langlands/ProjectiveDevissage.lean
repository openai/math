module

public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.Duality.EulerBasic
public import OAI.NumberTheory.Langlands.FRep.Proj
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.Duality.Cyclic
import OAI.NumberTheory.Langlands.Duality.Comparison

/-!
# Projective dévissage

If an additive invariant δ vanishes on projectives it vanishes identically.
We give an elementary proof for ℤ-valued invariants using permutation modules.
For each group element g let C g be cosets of its cyclic subgroup, and n g > 0
the number of fixed points of g there. The formal product ∏(n g − C g)
is a virtual set whose real character vanishes, hence δ vanishes there
by lattice comparison. By the cyclic-subgroup calculation, only the constant
term ∏ n g can contribute, forcing δ(1)=0. Apply this also after tensoring.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open FRep

theorem FRep.Proj.tensor {k G : Type} [Field k] [Group G]
    {X : FRep k G} (h : X.Proj) (Y : FRep k G) : (X.tensor Y).Proj := by
  intro _
  obtain ⟨t,ht⟩ := h
  refine ⟨TensorProduct.map t LinearMap.id, ?_⟩
  apply DFunLike.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    have e : transfer X X t x = x := by rw [ht]; rfl
    rw [transfer_apply] at e ⊢
    change ∑ g, TensorProduct.map (X.ρ g) (Y.ρ g) (TensorProduct.map t LinearMap.id
        (TensorProduct.map (X.ρ g⁻¹) (Y.ρ g⁻¹) (TensorProduct.tmul k x y))) =
          TensorProduct.tmul k x y
    simp [← TensorProduct.sum_tmul, e]


namespace Duality

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
variable {δ : FRep (ZMod p) G → ℤ}
local notation:max "χ" I:max => FRep.char (perm ℝ G I)
local notation:max "D" I:max => δ (perm (ZMod p) G I)

private theorem D_sum (hδ : IsAdditive δ)
    (I J : Type) [Finite I] [Finite J] [MulAction G I] [MulAction G J] :
    D (I ⊕ J) = D I + D J := by rw [hδ.iso (perm_sum ..), hδ.prod]

private theorem copies (hδ : IsAdditive δ)
    (I : Type) [Finite I] [MulAction G I] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (J : Type) (_ : Finite J) (_ : MulAction G J),
      (∀ g, χ J g = n * χ I g) ∧ D J = n * D I := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨I, inferInstance, inferInstance, by simp⟩
  | succ n _ ih =>
    obtain ⟨J, _, _, h, hd⟩ := ih
    refine ⟨J ⊕ I, inferInstance, inferInstance, ?_⟩
    simp [h, D_sum hδ, hd, add_mul]


variable [Finite G]

private theorem separate
    (hδ : IsAdditive δ) (hproj : ∀ X, X.Proj → δ X = 0) (hne : δ 1 ≠ 0)
    (s : Finset G) :
    ∃ (I J : Type) (_ : Finite I) (_ : Finite J) (_ : MulAction G I) (_ : MulAction G J),
      (∀ g ∈ s, χ I g = χ J g) ∧ D I ≠ D J := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit ⊕ Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, by simp, ?_⟩
    rw [D_sum hδ, hδ.iso (perm_unique ..)]
    omega
  | @insert a s _ ih =>
    obtain ⟨I, J, _, _, _, _, he, hd⟩ := ih
    let C := G ⧸ Subgroup.zpowers a
    let n := Nat.card {i : C // a • i = i}
    have hn : 0 < n := by
      have : Nonempty {i : C // a • i = i} := by
        refine ⟨↑(1:G), ?_⟩
        change (↑(a*1) : C) = _
        rw [mul_one, QuotientGroup.eq]
        simp
      exact Nat.card_pos
    obtain ⟨I', _, _, hi, hi'⟩ := copies hδ I hn
    obtain ⟨J', _, _, hj, hj'⟩ := copies hδ J hn
    refine ⟨I' ⊕ C × J, J' ⊕ C × I, inferInstance, inferInstance, inferInstance, inferInstance,
      ?_, ?_⟩
    · intro g hg
      simp only [char_perm_sum, char_perm_prod, Pi.add_apply, Pi.mul_apply, hi, hj]
      rcases Finset.mem_insert.mp hg with rfl|h
      · rw [show χ C g = n from char_perm .., add_comm]
      · rw [he g h]
    · rw [D_sum hδ, D_sum hδ, hi', hj', cyclic J hδ hproj a, cyclic I hδ hproj a, add_zero, add_zero]
      exact fun e => hd (mul_left_cancel₀ (by exact_mod_cast hn.ne') e)


/-- Core proof, parametrized by two standard facts about representations. -/
theorem devissage_of
    (hchar : ∀ X Y : FRep ℝ G, X.char = Y.char → X.Iso Y)
    (htensor : ∀ X Y Z W : FRep (ZMod p) G, X.SES Y Z →
      (X.tensor W).SES (Y.tensor W) (Z.tensor W))
    (hδ : IsAdditive δ) (hproj : ∀ X, X.Proj → δ X = 0) (W) : δ W = 0 := by
  cases nonempty_fintype G
  rw [← hδ.iso (one_tensor W)]
  by_contra hn
  have h : IsAdditive (fun X => δ (X.tensor W)) := fun _ _ _ he => hδ (htensor _ _ _ _ he)
  obtain ⟨I, J, _, _, _, _, he, hd⟩ :=
    separate h (fun _ hX => hproj _ (hX.tensor W)) hn Finset.univ
  exact hd (eq_of_real_iso h (hchar _ _ (funext (fun g => he g (Finset.mem_univ _)))))

