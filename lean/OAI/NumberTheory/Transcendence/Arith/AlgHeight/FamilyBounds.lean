module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Joint degree and height bounds for complex families

A family lies within a budget if it has finite range, generates a number field,
and its degree and logarithmic affine height together satisfy the bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ τ : Type} {r s : ℝ} {x : ι → ℂ}

/-- Arithmetic heightCost combining the joint degree and absolute logarithmic affine height. -/
def heightCost (x : ι → ℂ) : ℝ := 3 + (jointDegree x : ℝ) + affineHeight x

/-- The list is algebraic of controlled degree and absolute log-height. -/
structure HasBoundedHeightCost (x : ι → ℂ) (r : ℝ) : Prop where
  finite : (Set.range x).Finite
  pos : 0 < jointDegree x
  le : heightCost x ≤ r

lemma jointDegree_le_heightCost (x : ι → ℂ) : jointDegree x ≤ heightCost x := by
  unfold heightCost
  linarith only [affineHeight_nonneg x]

lemma affineHeight_le_heightCost (x : ι → ℂ) : affineHeight x ≤ heightCost x :=
  le_add_of_nonneg_left (by positivity)

lemma three_le_heightCost (x : ι → ℂ) : 3 ≤ heightCost x :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)) (affineHeight_nonneg _)

lemma four_le_heightCost (hx : 0 < jointDegree x) : 4 ≤ heightCost x := by
  unfold heightCost
  have : (1 : ℝ) ≤ jointDegree x := by exact_mod_cast hx
  linarith only [this, affineHeight_nonneg x]

lemma hasBoundedHeightCost [Finite ι] (hx : 0 < jointDegree x) : HasBoundedHeightCost x (heightCost x) :=
  ⟨Set.finite_range _, hx, le_rfl⟩

lemma jointDegree_coe (x : ι → qbar) :
    jointDegree (fun i => (x i : ℂ)) = jointDegree x :=
  jointDegree_map qbar.val x

lemma affineHeight_coe (x : ι → qbar) :
    affineHeight (fun i => (x i : ℂ)) = affineHeight x :=
  affineHeight_map qbar.val x

lemma hasBoundedHeightCost_coe {x : ι → qbar} (hx : (Set.range x).Finite)
    (h : 3 + jointDegree x + affineHeight x ≤ r) :
    HasBoundedHeightCost (fun i => (x i : ℂ)) r := by
  change HasBoundedHeightCost (fun i => qbar.val (x i)) r
  refine ⟨finiteRange_map hx _, ?_, ?_⟩
  · rw [jointDegree_map]
    exact jointDegree_pos hx
  · rwa [heightCost, jointDegree_map, affineHeight_map]

namespace HasBoundedHeightCost

lemma mono (hx : HasBoundedHeightCost x r) (h : r ≤ s) : HasBoundedHeightCost x s :=
  { hx with le := hx.le.trans h }

lemma degree (hx : HasBoundedHeightCost x r) : jointDegree x ≤ r := (jointDegree_le_heightCost x).trans hx.le

lemma height (hx : HasBoundedHeightCost x r) : affineHeight x ≤ r := (affineHeight_le_heightCost x).trans hx.le

lemma three (hx : HasBoundedHeightCost x r) : 3 ≤ r := (three_le_heightCost x).trans hx.le

lemma four (hx : HasBoundedHeightCost x r) : 4 ≤ r := (four_le_heightCost hx.pos).trans hx.le

lemma nonneg (hx : HasBoundedHeightCost x r) : 0 ≤ r := le_trans (by norm_num) hx.three

lemma one_le (hx : HasBoundedHeightCost x r) : 1 ≤ r := le_trans (by norm_num) hx.three

lemma isAlgebraic (hx : HasBoundedHeightCost x r) (i) : IsAlgebraic ℚ (x i) :=
  (jointDegree_pos_iff_of_finite hx.finite).mp hx.pos i

lemma exists_algebraic_lift (hx : HasBoundedHeightCost x r) :
    ∃ u : ι → qbar, x = (fun i => (u i : ℂ)) ∧ (Set.range u).Finite ∧
      3 + jointDegree u + affineHeight u ≤ r := by
  let u (i) : qbar := ⟨x i, (hx.isAlgebraic i).isIntegral⟩
  refine ⟨u, rfl, (finiteRange_map_iff qbar.val.injective).mp hx.finite, ?_⟩
  rw [← jointDegree_map qbar.val, ← affineHeight_map qbar.val]
  exact hx.le

lemma zero : HasBoundedHeightCost (0 : ι → ℂ) 4 := by
  have := hasBoundedHeightCost_coe (x := (0 : ι → qbar)) (r := 4) Set.finite_range_const (by norm_num)
  exact this

lemma one : HasBoundedHeightCost (1 : ι → ℂ) 4 := by
  have := hasBoundedHeightCost_coe (x := (1 : ι → qbar)) (r := 4) Set.finite_range_const (by norm_num)
  exact this

lemma select (hx : HasBoundedHeightCost x r) {y : κ → ℂ} (h : ∀ i, y i = 0 ∨ y i ∈ Set.range x) :
    HasBoundedHeightCost y r := by
  obtain ⟨u, rfl, hu, hu'⟩ := hx.exists_algebraic_lift
  have hv : ∀ i, ∃ a ∈ insert 0 (Set.range u), y i = (a : ℂ) := by
    intro i
    rcases h i with hi | ⟨j, hj⟩
    · exact ⟨0, .inl rfl, hi⟩
    · exact ⟨u j, .inr ⟨j, rfl⟩, hj.symm⟩
  choose v hv hw using hv
  rw [show y = (fun i => (v i : ℂ)) from funext hw]
  apply hasBoundedHeightCost_coe ((hu.insert 0).subset <| Set.range_subset_iff.mpr hv)
  exact (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (jointDegree_le_allow_zero hu hv)))
    (affineHeight_le_allow_zero hu hv)).trans hu'

lemma comp (hx : HasBoundedHeightCost x r) (f : κ → ι) : HasBoundedHeightCost (x ∘ f) r :=
  hx.select fun i => .inr ⟨f i, rfl⟩

private lemma degree_mul_height_le_sq (hx : HasBoundedHeightCost x r) :
    jointDegree x * affineHeight x ≤ r ^ 2 := by
  rw [sq]
  exact mul_le_mul hx.degree hx.height (affineHeight_nonneg _) hx.nonneg

lemma norm_le (hx : HasBoundedHeightCost x r) (i : ι) : ‖x i‖ ≤ Real.exp (r ^ 2) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr hx.degree_mul_height_le_sq)
  obtain ⟨u, rfl, hu, -⟩ := hx.exists_algebraic_lift
  rw [jointDegree_coe, affineHeight_coe]
  exact Emb.abv_le_affineHeight ⟨none, qbar.val.toRingHom⟩ hu i

lemma le_norm (hx : HasBoundedHeightCost x r) {i : ι} (hi : x i ≠ 0) :
    Real.exp (-(r ^ 2)) ≤ ‖x i‖ := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hx.degree_mul_height_le_sq)).trans ?_
  obtain ⟨u, rfl, hu, -⟩ := hx.exists_algebraic_lift
  rw [jointDegree_coe, affineHeight_coe]
  exact Emb.le_abv_affineHeight ⟨none, qbar.val.toRingHom⟩ hu
    (i := i) (fun h => hi (congrArg Subtype.val h))

lemma neg (hx : HasBoundedHeightCost x r) : HasBoundedHeightCost (-x) r := by
  obtain ⟨u, rfl, hu, hu'⟩ := hx.exists_algebraic_lift
  refine hasBoundedHeightCost_coe (finiteRange_map hu (-·)) ?_
  rw [affineHeight_neg hu]
  exact (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (jointDegree_mono hu
    (fun i => neg_mem <| mem_jointField u i)))) le_rfl).trans hu'

/-! The added constant in `heightCost` gives multiplicative bounds for combining families. -/

private lemma combine_heightCost_le {X Y Z A B C : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hZ : Z ≤ X * Y) (hC : C ≤ 1 + (A + B))
    (hr : 3 + X + A ≤ r) (hs : 3 + Y + B ≤ s) :
    3 + Z + C ≤ r * s := by
  apply le_trans _ (mul_le_mul hr hs (by positivity)
    (le_trans (by positivity) hr))
  linarith only [hZ, hC, hX, hY, hA, hB, mul_nonneg hA hY, mul_nonneg hX hB, mul_nonneg hA hB]

private lemma hasBoundedHeightCost_of_field_height {u : ι → qbar} {v : κ → qbar}
    (hu : (Set.range u).Finite) (hv : (Set.range v).Finite)
    (hr : 3 + jointDegree u + affineHeight u ≤ r)
    (hs : 3 + jointDegree v + affineHeight v ≤ s)
    {w : τ → qbar} (hw : (Set.range w).Finite)
    (h : affineHeight w ≤ 1 + (affineHeight u + affineHeight v))
    (hm : ∀ K : IntermediateField ℚ qbar, (∀ i, u i ∈ K) → (∀ j, v j ∈ K) → ∀ k, w k ∈ K) :
    HasBoundedHeightCost (fun k => (w k : ℂ)) (r * s) := by
  apply hasBoundedHeightCost_coe hw
  apply combine_heightCost_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (affineHeight_nonneg _) (affineHeight_nonneg _) _ h hr hs
  rw [← Nat.cast_mul, Nat.cast_le]
  apply le_trans _ (jointDegree_sumElim_le u v)
  exact jointDegree_mono (finiteRange_sumElim hu hv) (hm _
    (fun i => mem_jointField (Sum.elim u v) (.inl i))
    (fun j => mem_jointField (Sum.elim u v) (.inr j)))

lemma sumElim (hx : HasBoundedHeightCost x r) {y : κ → ℂ} (hy : HasBoundedHeightCost y s) :
    HasBoundedHeightCost (Sum.elim x y) (r * s) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.exists_algebraic_lift
  obtain ⟨v, rfl, hv, hs⟩ := hy.exists_algebraic_lift
  have h : Sum.elim (fun i => (u i : ℂ)) (fun j => (v j : ℂ)) =
      fun k => ((Sum.elim u v k : qbar) : ℂ) := by
    funext k
    cases k <;> rfl
  rw [h]
  refine hasBoundedHeightCost_of_field_height hu hv hr hs (finiteRange_sumElim hu hv)
    ((affineHeight_sumElim_le hu hv).trans (le_add_of_nonneg_left zero_le_one)) ?_
  rintro K f g (i | j)
  · exact f i
  · exact g j

lemma mul (hx : HasBoundedHeightCost x r) {y : ι → ℂ} (hy : HasBoundedHeightCost y s) : HasBoundedHeightCost (x * y) (r * s) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.exists_algebraic_lift
  obtain ⟨v, rfl, hv, hs⟩ := hy.exists_algebraic_lift
  exact hasBoundedHeightCost_of_field_height hu hv hr hs (finiteRange_map₂ hu hv (· * ·))
    ((affineHeight_mul_le hu hv).trans (le_add_of_nonneg_left zero_le_one))
    (fun _ f g i => mul_mem (f i) (g i))

lemma add (hx : HasBoundedHeightCost x r) {y : ι → ℂ} (hy : HasBoundedHeightCost y s) : HasBoundedHeightCost (x + y) (r * s) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.exists_algebraic_lift
  obtain ⟨v, rfl, hv, hs⟩ := hy.exists_algebraic_lift
  have : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact hasBoundedHeightCost_of_field_height hu hv hr hs (finiteRange_map₂ hu hv (· + ·))
    ((affineHeight_add_le hu hv).trans (add_le_add this le_rfl))
    (fun _ f g i => add_mem (f i) (g i))

lemma sub (hx : HasBoundedHeightCost x r) {y : ι → ℂ} (hy : HasBoundedHeightCost y s) : HasBoundedHeightCost (x - y) (r * s) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma option (hx : HasBoundedHeightCost x r) {a : ℂ} (ha : HasBoundedHeightCost (fun _ : Unit => a) s) :
    HasBoundedHeightCost (fun i => Option.elim i a x) (r * s) := by
  apply (hx.sumElim ha).select
  rintro (_|i)
  · exact .inr ⟨.inr (), rfl⟩
  · exact .inr ⟨.inl i, rfl⟩

end HasBoundedHeightCost

end OAI.NumberTheory.Transcendence.Arith
