module

public import OAI.LinearAlgebra.Langlands.EvalDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Rank bound from reduction

Cardinality argument for converting module-size bounds on reductions
to a rank bound, as used in Proposition reverse-limit.

Different accounting from Smith normal form: a minor with determinant
d gives, after any reduction, a column image containing d times the
target module. Hence if d is nonzero, we can cover the target by
boundedly many translates of the column image.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open LinearAlgebra.Langlands

open Matrix

variable {X Y O : Type*} [CommRing O] {n : ℕ}

/-- Projection on a finite set of rows: column span projects onto at
least a minor times the full target. -/
private theorem det_mem
    (v : Y → X → O) (x : Fin n → X) (y : Fin n → Y)
    (b : Fin n → O) :
    ∃ f ∈ Submodule.span O (Set.range v),
      ∀ i, f (x i) = (of fun i j => v (y j) (x i)).det * b i := by
  let A := of fun i j => v (y j) (x i)
  let c := A.adjugate *ᵥ b
  refine ⟨∑ j, c j • v (y j), Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)), ?_⟩
  have h : A *ᵥ c = A.det • b := by
    dsimp only [c]
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..) (congrFun h i)

/-- Column span has rank at most `n` after mapping to a field, if in
arbitrarily large finite quotients its size is at most the `n`th power
of the size of the ring. `O` should have finite quotients by any
nonzero principal ideal. -/
public theorem rank_le_of_reductions {K : Type*} [Field K]
    (i : O →+* K)
    (hfin : ∀ d : O, d ≠ 0 → ∃ s : Finset O,
      ∀ a, ∃ t ∈ s, ∃ b, a = t + d * b)
    (v : Y → X → O)
    (h : ∀ N : ℕ, ∃ (R : Type) (_ : CommRing R) (p : O →+* R),
      Function.Surjective p ∧ N < Nat.card R ∧
      let S := Submodule.span R (Set.range fun y x => p (v y x))
      Finite S ∧ Nat.card S ≤ Nat.card R ^ n) :
    Module.rank K (Submodule.span K (Set.range fun y x => i (v y x))) ≤ (n : Cardinal) := by
  apply rank_le_nat_iff_eval_det.mpr
  intro y x
  let A := of fun j k => v (y k) (x j)
  change (i.mapMatrix A).det = 0
  suffices A.det = 0 by rw [← i.map_det, this, map_zero]
  by_contra hd
  obtain ⟨s, hs⟩ := hfin A.det hd
  obtain ⟨R, _, p, hp, hR, hS⟩ := h (Nat.card (Fin (n+1) → s))
  let w := fun y x => p (v y x)
  let S := Submodule.span R (Set.range w)
  have hcov (a : R) : ∃ t : s, ∃ b : R, a = p t + (p.mapMatrix A).det * b := by
    obtain ⟨a,rfl⟩ := hp a
    obtain ⟨t,ht,b,rfl⟩ := hs a
    refine ⟨⟨t,ht⟩,p b,?_⟩
    rw [map_add, map_mul, p.map_det]
  let F : (Fin (n+1) → s) × S → Fin (n+1) → R :=
    fun tf j => p (tf.1 j) + tf.2.val (x j)
  have hF : Function.Surjective F := by
    intro a
    choose t b ha using (fun j => hcov (a j))
    obtain ⟨f,hf,he⟩ := det_mem w x y b
    refine ⟨⟨t, f, hf⟩, funext fun j => ?_⟩
    change p (t j) + f (x j) = _
    rw [ha,he]
    rfl
  let : Finite S := hS.1
  have hc := Nat.card_le_card_of_surjective F hF
  rw [Nat.card_fun, Nat.card_fin, pow_succ', Nat.card_prod] at hc
  have hc' := hc.trans (Nat.mul_le_mul_left _ hS.2)
  exact (Nat.mul_lt_mul_of_pos_right hR
    (pow_pos ((Nat.zero_le _).trans_lt hR) n)).not_ge hc'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
