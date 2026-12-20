module
public import OAI.NumberTheory.RankCircuits.Crystal.Recess
public import OAI.NumberTheory.RankCircuits.Crystal.Iris
public import OAI.NumberTheory.RankCircuits.Grid.Permute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Recess
open Square Real Matrix Classical

variable {K : Type} [Field K] {p : Nat.Primes} {I : Type} [Fintype I]
  (v : FinEmb K p) {A B : Matrix I I K}

omit [Fintype I] in
def ThinRow (r : ℝ) (A : Matrix I I K) :=
  ∀ i, Nat.card {j | A i j ≠ 0} ≤ exp r

omit [Fintype I] in
def Bounded (A : Matrix I I K) :=
  ∀ i j, ‖v (A i j)‖ ≤ 1

def EvenUnit (A : Matrix I I K) :=
  Function.Injective A.mulVec ∧ Bounded v A ∧ Bounded v A⁻¹

lemma EvenUnit.extend (h : EvenUnit v A) (near : ∀ i j, ‖v (B i j - A i j)‖ < 1) :
    EvenUnit v B := by
  have a_inv : A⁻¹ * A = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp h.1))
  have lower (x : I → K) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ i, ‖v ((B *ᵥ x) i)‖ ≤ r)
      (i : I) : ‖v (x i)‖ ≤ r := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v (x j)‖) ⟨i, by simp⟩
    suffices ‖v (x j)‖ ≤ r from (hj _ (by simp)).trans this
    by_contra! gt
    have pos := hr.trans_lt gt
    have via (C : Matrix I I K) (y : I → K) (k)
        (lt : ∀ l, ‖v (C k l)‖ * ‖v (y l)‖ < ‖v (x j)‖) :
        ‖v ((C *ᵥ y) k)‖ < ‖v (x j)‖ := by
      obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ
        (fun l => ‖v (C k l * y l)‖) ⟨i,by simp⟩
      rw [mulVec,dotProduct,map_sum]
      exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hl).trans_lt
        (by rw [map_mul,norm_mul]; exact lt l)
    have too (k : I) : ‖v ((A *ᵥ x) k)‖ < ‖v (x j)‖ := by
      rw [show A = B + -(B-A) by abel,add_mulVec,neg_mulVec,Pi.add_apply,Pi.neg_apply,map_add]
      refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ((hx _).trans_lt gt) ?_)
      rw [map_neg,norm_neg]
      refine via _ _ k fun l => ?_
      rw [Matrix.sub_apply]
      exact (mul_le_mul_of_nonneg_left (hj _ (by simp)) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left pos (near k l))
    have := via A⁻¹ (A *ᵥ x) j fun l =>
      (mul_le_of_le_one_left (norm_nonneg _) (h.2.2 j l)).trans_lt (too l)
    simp [a_inv] at this
  have inj : Function.Injective B.mulVec := by
    intro x y e
    apply sub_eq_zero.mp
    funext i
    exact (map_eq_zero v).mp (norm_le_zero_iff.mp
      (lower (x-y) 0 le_rfl (by simp [mulVec_sub,e]) i))
  refine ⟨inj, fun i j => ?_, fun i j => lower (fun k => B⁻¹ k j) 1 zero_le_one ?_ i⟩
  · rw [←sub_add_cancel (B i j) (A i j), map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (near i j).le (h.2.1 i j))
  · intro k
    change ‖v ((B*B⁻¹) k j)‖ ≤ 1
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      (mulVec_injective_iff_isUnit.mp inj)),Matrix.one_apply]
    split <;> simp

lemma transverse (h : Function.Injective A.mulVec) :
    ∃ σ : Equiv.Perm I, ∀ i, A (σ i) i ≠ 0 := by
  have ne := ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp h)).ne_zero
  rw [det_apply] at ne
  obtain ⟨σ,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  refine ⟨σ,fun i eq => e ?_⟩
  rw [Finset.prod_eq_zero (f:=fun i => A (σ i) i) (Finset.mem_univ i) eq,smul_zero]

def cross (σ : Equiv.Perm I) : Matrix I I K :=
  .of fun i j => if i = σ j then 1 else 0

omit [Fintype I] in
lemma cross_bounded (σ : Equiv.Perm I) : Bounded v (cross σ) := by
  intro i j
  simp only [cross,Matrix.of_apply]
  split <;> simp

lemma cross_unit (σ : Equiv.Perm I) : EvenUnit v (cross σ) := by
  have eq : (cross σ⁻¹ : Matrix I I K) * cross σ = 1 := by
    ext i j
    simp [mul_apply,cross,Matrix.one_apply]
  exact ⟨mulVec_injective_iff_isUnit.mpr ⟨⟨_,_,mul_eq_one_comm.mp eq,eq⟩,rfl⟩,
    cross_bounded v _, by rw [inv_eq_left_inv eq]; exact cross_bounded v _⟩

variable [NumberField K]

lemma pinch [PlaceAPI] (N n : ℕ) (hn : 0 < n) (x : FinEmb K p → K) (z : K)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w)
    (h : ∀ v : FinEmb K p, ‖v (x v)‖ ≤ 1)
    (hz : z = 0 ∨ z = 1) (fuse : (∀ v, x v = 0) → z = 0) :
    ∃ y, Hit p N n x z y ∧ IsIntegral ℤ y ∧ (y ≠ 0 → ∃ v, x v ≠ 0) := by
  rcases Classical.em (∀ v, x v = 0) with e | e
  · obtain rfl := fuse e
    exact ⟨0,⟨by simp [(exp_pos _).le], by simp [e,err_nonneg], by simp, by simp⟩,
      isIntegral_zero,by simp⟩
  push Not at e
  obtain ⟨y,g⟩ := hit N n x z hx
  refine ⟨y,g,integral_of_fin ?_,fun _ => e⟩
  intro q w
  by_cases eq : q=p
  · subst q
    rw [←sub_add_cancel y (x w),map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((g.aim w).trans (err_lt hn).le) (h w))
  exact g.bound hz eq w


theorem stitch [PlaceAPI] (N n : ℕ) (hn : 0 < n) (x : FinEmb K p → Matrix I I K)
    (hx : ∀ v w : FinEmb K p, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w)
    (hu : ∀ v, EvenUnit v (x v)) (r : ℝ) (hr : 0 ≤ r) (thin : ∀ v, ThinRow r (x v)) :
    ∃ A : Matrix I I K, Function.Injective A.mulVec ∧
      Clear A 1 (log (Module.finrank ℚ K) + r + fee K p N n) ∧
      (∀ q : Nat.Primes, q.val ≤ N → ∀ w : FinEmb K q, EvenUnit w A) ∧
      (∀ i j, A i j ≠ 0 → ∃ v, x v i j ≠ 0) ∧
      ∀ v : FinEmb K p, ∀ i j, ‖v (A i j - x v i j)‖ ≤ err p n := by
  let base : FinEmb K p := Classical.ofNonempty
  obtain ⟨σ,hσ⟩ := transverse (hu base).1
  choose y hit int supp using fun i j => pinch N n hn (fun v => x v i j) (cross σ i j)
    (fun v w g => by rw [hx v w g]) (fun v => (hu v).2.1 i j) (by simp [cross]; tauto)
    (by
      intro h
      simp only [cross,Matrix.of_apply]
      split
      · subst i; exact (hσ _ (h base)).elim
      · rfl)
  have good (v) : EvenUnit v (Matrix.of y) := EvenUnit.extend v (hu v)
    (fun i j => ((hit i j).aim v).trans_lt (err_lt hn))
  refine ⟨Matrix.of y,(good base).1,(Integral.clear int).mono (rowHt_le.mpr ⟨?_,?_⟩),
    ?_,supp,fun v i j => (hit i j).aim v⟩
  · have := fee_nonneg (K:=K) (q:=p) N n
    have := log_nonneg (by exact_mod_cast Module.finrank_pos : (1:ℝ) ≤ Module.finrank ℚ K)
    positivity
  · intro φ i
    let s (v) : Finset I := {j | x v i j ≠ 0}
    let t := Finset.univ.biUnion s
    have tc : (t.card:ℝ) ≤ Module.finrank ℚ K * exp r := by
      refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (Finset.sum_le_card_nsmul _ _ (exp r) (fun v _ => ?_)).trans_eq ?_
      · specialize thin v i
        rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at thin
      · rw [nsmul_eq_mul, Finset.card_univ, NumberField.Embeddings.card]
    rw [← Finset.sum_subset (Finset.subset_univ t) ?_, exp_add, exp_add,
      exp_log (by exact_mod_cast Module.finrank_pos)]
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => (hit i j).arch φ)).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right tc (exp_pos _).le
    · intro j _ hj
      simp only [norm_eq_zero,map_eq_zero]
      exact not_not.mp fun ne => hj (by simpa [t,s] using supp i j ne)
  · intro q le w
    by_cases eq : q=p
    · subst q; exact good w
    exact EvenUnit.extend w (cross_unit w σ) (fun i j => (hit i j).recess q eq le w)

section
omit [NumberField K]

lemma ThinRow.mono {r} (h : ThinRow r B)
    (σ τ : Equiv.Perm I) (g : ∀ i j, A i j ≠ 0 → B (σ i) (τ j) ≠ 0) :
    ThinRow r A := by
  intro i
  refine (Nat.cast_le.mpr ?_).trans (h (σ i))
  exact Nat.card_le_card_of_injective
    (fun j => ⟨τ j.val,g _ _ j.property⟩)
    (fun _ _ e => Subtype.ext (τ.injective (congrArg Subtype.val e)))

omit [Fintype I]
lemma ThinRow.param {r : ℝ} {S : Type} [Finite S]
    (size : Nat.card S ≤ exp r)
    (f : I → S → I) (g : ∀ i j, A i j ≠ 0 → ∃ x, f i x = j) :
    ThinRow r A := by
  intro i
  choose w hw using fun j : {j | A i j ≠ 0} => g i j.val j.property
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective w
    (fun a b e => Subtype.ext ((hw a).symm.trans (e ▸ hw b))))).trans size

lemma thin_cross {r : ℝ} (h : 0 ≤ r) (σ : Equiv.Perm I) : ThinRow r (cross (K:=K) σ) := by
  apply ThinRow.param _ (fun i (_ : Unit) => σ⁻¹ i)
  · simp [cross,Equiv.symm_apply_eq]
  · simpa using one_le_exp h

end
end OAI.NumberTheory.RankCircuits.Crystal.Recess
