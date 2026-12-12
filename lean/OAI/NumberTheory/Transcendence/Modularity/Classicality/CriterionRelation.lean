module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionRank
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionStable

/-!
# Homogeneous relation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

private lemma integer_kernel {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (r : A.rank < Fintype.card J)
    (h : ∀ i j, ∃ z : ℤ, (z : ℂ) = A i j) :
    ∃ c : J → ℤ, (∃ j, c j ≠ 0) ∧ ∀ i, ∑ j, A i j * (c j : ℂ) = 0 := by
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp
    (mt A.injective_mulVec_iff_rank.mp r.ne)
  let x := a-b
  have hx : A.mulVec x = 0 := by rw [Matrix.mulVec_sub, e, sub_self]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (sub_ne_zero.mpr ne)
  let V := Submodule.span ℤ (Set.range x)
  let v (j) : V := ⟨x j, Submodule.subset_span ⟨_,rfl⟩⟩
  have : Module.Finite ℤ V := Module.Finite.span_of_finite _ (Set.finite_range x)
  have : Module.Free ℤ V := Module.free_of_finite_type_torsion_free'
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℤ
    (show v j ≠ 0 from fun h => hj (congrArg Subtype.val h))
  choose m hm using h
  refine ⟨fun j => l (v j), ⟨j, hl⟩, fun i => ?_⟩
  have z : ∑ j, m i j • v j = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v, zsmul_eq_mul, hm]
    exact congrFun hx i
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero, Int.cast_sum, Int.cast_mul, hm,
    Int.cast_zero] using congrArg (fun a => (l a : ℂ)) z

structure Relation (f : Series) (k : ℕ) where
  I : Type
  [fin : Fintype I]
  inhabited : Nonempty I
  w : I → Word
  inj : Function.Injective w
  wt (i : I) : (w i).wt 0 = k
  c : I → ℤ
  nz (i : I) : c i ≠ 0
  van : ∑ i, (c i : Series) * (w i).val f = 0

attribute [instance] Relation.fin

open Polynomial in
private lemma interpolate {R I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    {x : I → R} (inj : Function.Injective x) (v : J → R) (w : J → ℕ) (d : ℕ)
    (van : ∀ i, ∑ j, v j * x i ^ w j = 0)
    (le : ∀ j, w j ≤ d) (size : d < Fintype.card I) (k : ℕ) :
    ∑ j, (if w j = k then v j else 0) = 0 := by
  let p : R[X] := ∑ j, monomial (w j) (v j)
  have he : p = 0 := by
    refine p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj (fun i => ?_) (lt_of_le_of_lt ?_ size)
    · simpa [p, eval_finsetSum] using van i
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_monomial_le ..).trans (le j))
  simpa [p, coeff_monomial, finsetSum_coeff] using congrArg (fun p : R[X] => p.coeff k) he

/-- Subsum criterion; convenient also for partial derivatives. -/
theorem relation_of_support {J : Type} [Fintype J] {f : Series} {k : ℕ}
    (w : J → Word) (c : J → ℤ)
    (ne : ∃ j, c j ≠ 0) (inj : Set.InjOn w {j | c j ≠ 0})
    (wt : ∀ j, c j ≠ 0 → (w j).wt 0 = k)
    (van : ∑ j, (c j : Series) * (w j).val f = 0) :
    Nonempty (Relation f k) := by
  obtain ⟨j,hj⟩ := ne
  refine ⟨{
    I := {j // c j ≠ 0}
    inhabited := ⟨⟨j,hj⟩⟩
    w := fun j => w j.val
    inj := fun _ _ h => Subtype.ext (inj (Subtype.property _) (Subtype.property _) h)
    wt := fun j => wt _ j.property
    c := fun j => c j.val
    nz := fun j => j.property
    van := ?_
  }⟩
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => c j ≠ 0) (by simp)
    (fun j => (c j : Series) * (w j).val f),
    Finset.sum_filter]
  refine Eq.trans ?_ van
  exact Finset.sum_congr rfl fun i _ => by by_cases h : c i = 0 <;> simp [h]

theorem relation_exists {B s : ℕ} (hs : 0 < s)
    {f : Series} (hf : f ∈ integral)
    (rank : ∀ᶠ m in atTop, SmallRank B s (qd^B * f) m) :
    ∃ k, Nonempty (Relation f k) := by
  let g := qd^B * f
  have hg : g ∈ integral := mul_mem (pow_mem qd_integral _) hf
  obtain ⟨m,r,st,hms,hmb⟩ := (rank.and ((stable rank).and
    ((eventually_gt_atTop s).and (eventually_gt_atTop ((12 + 12*B)*4))))).exists
  have hm : 1 ≤ m := by omega
  let I := Fin (m^20)
  let J := Word.Box (m^19)
  let w (j : J) := Word.ofBox j
  have deg (j : J) : (w j).deg ≤ 4*m^19 := by
    dsimp [w, Word.ofBox, Word.deg]
    omega
  let x (i : I) := 1 + i.val * s
  have inj : Function.Injective (fun i => (x i : Series)) := by
    intro i j he
    have : x i = x j := by simpa using congrArg PowerSeries.constantCoeff he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel this))
  have xb (i) : x i ≤ m^513 := calc
    _ ≤ (i.val + 1) * s := by dsimp [x]; rw [add_mul, one_mul]; omega
    _ ≤ m^20 * m := Nat.mul_le_mul i.isLt hms.le
    _ ≤ _ := by rw [← pow_succ]; apply Nat.pow_le_pow_right hm; decide

  have card : m^64 ≤ Fintype.card J := by
    simp only [J, Word.Box, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right hm (by decide)
  have rr := r (fun i : I × Fin (m^512) => x i.1) (fun i => i.2.val)
    w (fun i => by simp [x, Nat.ModEq]) (fun i => xb _) (fun i => i.2.isLt.le)
    (fun j => (deg j).trans (Nat.mul_le_mul_right _ (by decide)))
  obtain ⟨c, ⟨j,hj⟩, hc⟩ := integer_kernel _ (rr.trans_le card)
    (fun i j => mem_integral.mp (flag_integral (val_integral hg (w j)) _ _) _)
  have van (i : I) :
      ∑ j, (c j : Series) * (w j).val g * (x i : Series) ^ (w j).wt B = 0 := by
    have eq : ∑ j, (c j : ℂ) • (w j).tag B g (x i) = 0 := by
      refine st _ (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (piece_val (deg j))))) ?_
      ext n
      simp only [cut, LinearMap.pi_apply, Pi.zero_apply]
      rw [map_sum]
      refine (Finset.sum_congr rfl ?_).trans (hc (i,n))
      intro j _
      rw [map_smul, smul_eq_mul]
      exact mul_comm _ _
    refine (Finset.sum_congr rfl ?_).trans eq
    intro j _
    simp [Word.tag, flag, Algebra.smul_def, mul_assoc, mul_comm]
  let k := (w j).wt B
  have cardI : (12+12*B) * (4*m^19) < Fintype.card I := by
    dsimp [I]
    rw [Fintype.card_fin, ← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hmb (pow_pos hm _)).trans_le (pow_succ' m 19).symm.le
  have eq := interpolate inj (fun j => (c j : Series) * (w j).val g) (fun j => (w j).wt B)
    _ van (fun j => ((w j).wt_le B).trans (Nat.mul_le_mul_left _ (deg j))) cardI k
  refine ⟨k, relation_of_support (fun j => (w j).clear B)
    (fun j => if (w j).wt B = k then c j else 0) ⟨j, by simpa [k]⟩
    (((Word.clear_injective B).comp (Word.ofBox_injective _)).injOn) ?_ ?_⟩
  · intro j hne
    rw [Word.wt_clear]
    exact of_not_not (fun h => hne (ite_eq_right h))
  · refine (Finset.sum_congr rfl ?_).trans eq
    intro j _
    simp [Word.val, Word.eval_clear, g]

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
