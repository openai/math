module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.FamilyBounds
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Height bounds for matrices and invariant tensors

The estimates use entries of an invertible matrix and its inverse. A small
representative of a comparison coset bounds the image of each invariant tensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Groups Matrix

variable {ι κ : Type} {r s : ℝ} {x : ι → ℂ}

/-- Exponent for applying a tensor operation. -/
def tensorHeightCostExponent : TensorExpr → ℕ
  | .x | .one => 1
  | .plus e f | .tens e f => tensorHeightCostExponent e + tensorHeightCostExponent f
  | .dual e => tensorHeightCostExponent e

variable {m n : Type} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

namespace HasBoundedHeightCost

lemma directSum {A : GL m ℂ} {B : GL n ℂ}
    (hA : HasBoundedHeightCost (glEntries A) r) (hB : HasBoundedHeightCost (glEntries B) s) :
    HasBoundedHeightCost (glEntries (glSum (A, B))) (r * s) := by
  apply (hA.sumElim hB).select
  rintro ⟨b, i | i, j | j⟩
  · exact .inr ⟨.inl (b, i, j), by cases b <;> rfl⟩
  · left
    cases b <;> rfl
  · left
    cases b <;> rfl
  · exact .inr ⟨.inr (b, i, j), by cases b <;> rfl⟩

lemma kronecker {A : GL m ℂ} {B : GL n ℂ}
    (hA : HasBoundedHeightCost (glEntries A) r) (hB : HasBoundedHeightCost (glEntries B) s) :
    HasBoundedHeightCost (glEntries (glTens (A, B))) (r * s) := by
  have h :
      glEntries (glTens (A, B)) =
        ((glEntries A) ∘ fun v => (v.1, v.2.1.1, v.2.2.1)) *
        ((glEntries B) ∘ fun v => (v.1, v.2.1.2, v.2.2.2)) := by
    funext ⟨b, i, j⟩
    cases b <;> rfl
  rw [h]
  exact (hA.comp _).mul (hB.comp _)

lemma dual {A : GL m ℂ} (hA : HasBoundedHeightCost (glEntries A) r) :
    HasBoundedHeightCost (glEntries (glDual A)) r := by
  apply hA.select
  rintro ⟨b, i, j⟩
  exact .inr ⟨(!b, j, i), by cases b <;> rfl⟩

lemma oneGL : HasBoundedHeightCost (glEntries (1 : GL n ℂ)) 4 := by
  apply (one (ι := Unit)).select
  rintro ⟨b, i, j⟩
  have : glEntries (1 : GL n ℂ) (b, i, j) = if i = j then 1 else 0 := by
    cases b <;> simp [Matrix.one_apply]
  rw [this]
  split
  · exact .inr ⟨(), rfl⟩
  · exact .inl rfl

lemma eval {A : GL m ℂ} (hA : HasBoundedHeightCost (glEntries A) r) (e : TensorExpr) :
    HasBoundedHeightCost (glEntries (e.eval A)) (r ^ tensorHeightCostExponent e) := by
  induction e with
  | x =>
    rw [tensorHeightCostExponent, pow_one]
    exact hA
  | one =>
    rw [tensorHeightCostExponent, pow_one, TensorExpr.eval_one]
    exact oneGL.mono hA.four
  | plus e f he hf =>
    rw [tensorHeightCostExponent, pow_add]
    exact he.directSum hf
  | tens e f he hf =>
    rw [tensorHeightCostExponent, pow_add]
    exact he.kronecker hf
  | dual e he =>
    rw [tensorHeightCostExponent]
    exact he.dual

end HasBoundedHeightCost

lemma mulVec_degree_height_bounds {A : Matrix κ ι ℂ} [Fintype ι] [Finite κ]
    (hA : 0 < jointDegree (fun p : κ × ι => A p.1 p.2)) (hx : 0 < jointDegree x) :
    0 < jointDegree (A *ᵥ x) ∧
    jointDegree (A *ᵥ x) ≤ jointDegree (fun p : κ × ι => A p.1 p.2) * jointDegree x ∧
    affineHeight (A *ᵥ x) ≤
      Real.log (Fintype.card ι) + affineHeight (fun p : κ × ι => A p.1 p.2) +
        affineHeight x := by
  obtain ⟨u, eu, hu, -⟩ := (hasBoundedHeightCost hA).exists_algebraic_lift
  obtain ⟨v, rfl, hv, -⟩ := (hasBoundedHeightCost hx).exists_algebraic_lift
  let w : κ → qbar := fun i => ∑ j, u (i, j) * v j
  have hz : (A *ᵥ fun j => (v j : ℂ)) = fun i => (w i : ℂ) := by
    funext i
    change ∑ j, A i j * qbar.val (v j) = qbar.val (∑ j, u (i, j) * v j)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    rw [show A i j = qbar.val (u (i, j)) from congrFun eu (i, j)]
  rw [hz, eu]
  simp only [jointDegree_coe, affineHeight_coe]
  refine ⟨jointDegree_pos (Set.finite_range _), ?_, ?_⟩
  · apply le_trans _ (jointDegree_sumElim_le u v)
    apply jointDegree_mono (finiteRange_sumElim hu hv)
    exact fun i => sum_mem fun j _ => mul_mem (mem_jointField (Sum.elim u v) (.inl (i, j)))
      (mem_jointField (Sum.elim u v) (.inr j))
  · rw [add_assoc]
    exact le_trans (affineHeight_sum_le_joint (x := fun i j => u (i, j) * v j)
        (Set.finite_range _) Finset.univ)
      (add_le_add (by rw [Finset.card_univ])
        ((affineHeight_mul_le hu (finiteRange_comp hv Prod.snd)).trans
          (add_le_add le_rfl (affineHeight_comp_le hv _))))

lemma HasBoundedHeightCost.of_bounds [Finite κ] {y : κ → ℂ} (hx : HasBoundedHeightCost x s)
    (hr : 2 ≤ r)
    (hy : 0 < jointDegree y) (hd : jointDegree y ≤ r * jointDegree x)
    (hh : affineHeight y ≤ r + affineHeight x) :
    HasBoundedHeightCost y (r * s) := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  refine (hasBoundedHeightCost hy).mono (le_trans ?_ (mul_le_mul_of_nonneg_left hx.le hr0))
  unfold heightCost
  linarith only [hd, hh, hr, le_mul_of_one_le_left (affineHeight_nonneg x)
    (show 1 ≤ r by linarith only [hr])]

lemma HasBoundedHeightCost.mulVec {A : Matrix κ ι ℂ} [Fintype ι] [Finite κ]
    (hA : HasBoundedHeightCost (fun p : κ × ι => A p.1 p.2) r)
    (hx : HasBoundedHeightCost x s) :
    HasBoundedHeightCost (A *ᵥ x) ((Real.log (Fintype.card ι) + r) * s) := by
  have h : r ≤ Real.log (Fintype.card ι) + r :=
    le_add_of_nonneg_left (Real.log_natCast_nonneg _)
  obtain ⟨hy, hd, hh⟩ := mulVec_degree_height_bounds hA.pos hx.pos
  refine hx.of_bounds (le_trans (by norm_num) (hA.three.trans h)) hy ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_right (hA.degree.trans h) (Nat.cast_nonneg _))
    exact_mod_cast hd
  · exact hh.trans (add_le_add (add_le_add le_rfl hA.height) le_rfl)


/-- The comparison coset of each algebraic point contains an element whose degree and
height are bounded by a fixed power of the parameter heightCost. -/
def HasPolynomialHeightCoset (c : (ι → ℂ) → GL n ℂ)
    (M : (ι → ℂ) → Subgroup (GL n ℂ)) (U : Set (ι → ℂ)) : Prop :=
  ∃ d : ℕ, ∀ b ∈ U, 0 < jointDegree b →
    ∃ g ∈ M b, HasBoundedHeightCost (glEntries (c b * g)) (heightCost b ^ d)

/-- On algebraic fibers the coset has a point whose degree and logarithmic height
are polynomially controlled by the degree and logarithmic height of the parameter.
Here and below put the matrix together with its inverse. -/
def HasPolynomialHeightComparisonCoset (c : (ι → ℂ) → GL n ℂ) (M : (ι → ℂ) → MHS n) (U : Set (ι → ℂ)) : Prop :=
  ∃ d : ℕ, ∀ b ∈ U, 0 < jointDegree b →
    ∃ g ∈ (M b).mt, HasBoundedHeightCost (glEntries (c b * g)) (heightCost b ^ d)

lemma hasPolynomialHeightComparisonCoset_iff (c : (ι → ℂ) → GL n ℂ)
    (M : (ι → ℂ) → MHS n) (U : Set (ι → ℂ)) :
    HasPolynomialHeightComparisonCoset c M U ↔ HasPolynomialHeightCoset c (fun b => (M b).mt) U := Iff.rfl


/-! ### Invariant tensors -/

variable {c : (ι → ℂ) → GL n ℂ} {M : (ι → ℂ) → Subgroup (GL n ℂ)} {U : Set (ι → ℂ)}

/-- Polynomial bounds on coset representatives restrict to a subset. -/
lemma HasPolynomialHeightCoset.mono (h : HasPolynomialHeightCoset c M U) {V} (hV : V ⊆ U) : HasPolynomialHeightCoset c M V := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, fun b hb => h b (hV hb)⟩

lemma HasPolynomialHeightCoset.invariant_tensor_bounds (h : HasPolynomialHeightCoset c M U) (e : TensorExpr) :
    ∃ d : ℕ, 0 < d ∧ ∀ b ∈ U, 0 < jointDegree b →
      ∀ v, (∀ g ∈ M b, (e.eval g).val *ᵥ v = v) → 0 < jointDegree v →
        0 < jointDegree ((e.eval (c b)).val *ᵥ v) ∧
        jointDegree ((e.eval (c b)).val *ᵥ v) ≤ heightCost b ^ d * jointDegree v ∧
        affineHeight ((e.eval (c b)).val *ᵥ v) ≤ heightCost b ^ d + affineHeight v := by
  obtain ⟨p, h⟩ := h
  let L := Real.log (Fintype.card (e.idx n))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 3)
  refine ⟨max k (p * tensorHeightCostExponent e) + 1, Nat.succ_pos _, ?_⟩
  intro b hb hb' v hv hv'
  obtain ⟨g, hg, hg'⟩ := h b hb hb'
  have hA := (hg'.eval e).comp (fun ij => (false, ij))
  let A := (e.eval (c b * g)).val
  rw [← pow_mul] at hA
  have hc : 1 ≤ heightCost b := le_trans (by norm_num) (three_le_heightCost b)
  have hA' : HasBoundedHeightCost (fun ij : e.idx n × e.idx n => A ij.1 ij.2)
      (heightCost b ^ max k (p * tensorHeightCostExponent e)) :=
    hA.mono (pow_le_pow_right₀ hc (le_max_right _ _))
  obtain ⟨hy, hd, hh⟩ := mulVec_degree_height_bounds hA'.pos hv'
  have heq : A *ᵥ v = (e.eval (c b)).val *ᵥ v := by
    unfold A
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hv g hg]
  rw [← heq]
  refine ⟨hy, ?_, hh.trans (add_le_add ?_ le_rfl)⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (hA'.degree.trans (pow_le_pow_right₀ hc (Nat.le_succ _))) (Nat.cast_nonneg _))
    exact_mod_cast hd
  · have hL : L ≤ heightCost b ^ max k (p * tensorHeightCostExponent e) :=
      (hk.le.trans (pow_le_pow_left₀ (by norm_num) (three_le_heightCost b) _)).trans
        (pow_le_pow_right₀ hc (le_max_left _ _))
    refine (add_le_add hL hA'.height).trans ?_
    rw [pow_succ, ← mul_two]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (three_le_heightCost b)) hA'.nonneg

lemma HasPolynomialHeightCoset.tensor (h : HasPolynomialHeightCoset c M U) (e : TensorExpr) :
    ∃ d : ℕ, ∀ b ∈ U, 0 < jointDegree b →
      ∀ v, (∀ g ∈ M b, (e.eval g).val *ᵥ v = v) →
        ∀ r, HasBoundedHeightCost v r → HasBoundedHeightCost ((e.eval (c b)).val *ᵥ v) (heightCost b ^ d * r) := by
  obtain ⟨d, hd, h⟩ := h.invariant_tensor_bounds e
  refine ⟨d, ?_⟩
  intro b hb hb' v hv r hr
  obtain ⟨hy, hdy, hhy⟩ := h b hb hb' v hv hr.pos
  have ht : 2 ≤ heightCost b := le_trans (by norm_num) (three_le_heightCost b)
  exact hr.of_bounds (ht.trans (le_self_pow₀ (le_trans (by norm_num) ht) hd.ne')) hy hdy hhy

end OAI.NumberTheory.Transcendence.Arith
