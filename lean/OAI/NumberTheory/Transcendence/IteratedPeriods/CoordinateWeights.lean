module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily

import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

/-!
# Weight filtrations in adapted coordinates

In an adapted basis, the step of the weight filtration is determined by
vanishing in coordinates of larger weight. This description is compatible
with tensor products, direct sums and duals.
-/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {a : n → ℤ} {b : m → ℤ}

section Fibers

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
  {X : RSys K I n} {Y : RSys K I m}

variable
  (ha : ∀ k v, v ∈ X.W h k ↔ ∀ i, k < a i → v i = 0)
  (hb : ∀ k v, v ∈ Y.W h k ↔ ∀ j, k < b j → v j = 0)

include ha in
lemma single_mem_weightFiltration (i : n) {k : ℤ} (hi : a i ≤ k) (z : ℂ) :
    Pi.single i z ∈ X.W h k := by
  refine (ha _ _).mpr fun j hj => Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact not_lt.mpr hi hj

include ha hb in
lemma mem_sum_weightFiltration_iff (k : ℤ) (v) :
    v ∈ (X.sum Y).W h k ↔ ∀ i, k < Sum.elim a b i → v i = 0 := by
  rw [RSys.sum_W, mem_sumSub, ha, hb, Sum.forall]
  rfl

include ha hb in
lemma mem_tens_weightFiltration_iff (hX : X.IsMHS h) (hY : Y.IsMHS h) (k : ℤ) (v) :
    v ∈ (X.tens Y).W h k ↔ ∀ i, k < a i.1 + b i.2 → v i = 0 := by
  rw [hX.exhausts.tens_W hY.exhausts]
  constructor
  · rintro hv ⟨i, j⟩ (hij : k < a i + b j)
    let S : Submodule ℂ (n × m → ℂ) := LinearMap.ker (LinearMap.proj (i, j))
    suffices convSub vecTensor (X.W h) (Y.W h) k ≤ S from this hv
    refine convSub_le fun p q hpq => Submodule.map₂_le.mpr fun x hx y hy => ?_
    change x i * y j = 0
    by_cases hi : p < a i
    · exact mul_eq_zero.mpr (.inl ((ha _ _).mp hx i hi))
    · exact mul_eq_zero.mpr (.inr ((hb _ _).mp hy j (by omega)))
  · intro hv
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    rintro ⟨i, j⟩ -
    by_cases hij : k < a i + b j
    · rw [hv _ hij, Pi.single_zero]
      exact Submodule.zero_mem _
    have hj : b j ≤ k - a i := by omega
    have := apply_mem_convSub vecTensor (single_mem_weightFiltration ha i le_rfl 1)
      (single_mem_weightFiltration hb j hj (v (i, j)))
    rwa [vecTensor_single_single, one_mul, add_sub_cancel] at this

include ha in
lemma mem_dual_weightFiltration_iff (hX : X.IsMHS h) (k : ℤ) (v) :
    v ∈ X.dual.W h k ↔ ∀ i, k < -a i → v i = 0 := by
  rw [hX.exhausts.dual_W, mem_dotPerp]
  constructor
  · intro hv i hi
    simpa using hv _ (single_mem_weightFiltration ha i (by omega) 1)
  · intro hv w hw
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : k < -a i
    · rw [hv i hi, zero_mul]
    · rw [(ha _ _).mp hw i (by omega), mul_zero]

lemma mem_unit_weightFiltration_iff (k : ℤ) (v) :
    v ∈ (RSys.unit K I).W h k ↔ ∀ i, k < 0 → v i = 0 := by
  rw [(RSys.unit_hasMHS K h).W_eq]
  change v ∈ (if 0 ≤ k then (⊤ : Submodule ℂ (Unit → ℂ)) else ⊥) ↔ _
  split
  · rename_i hk
    exact iff_of_true trivial (fun _ h => (not_lt.mpr hk h).elim)
  · rename_i hk
    rw [Submodule.mem_bot, funext_iff]
    simp [(not_le.mp hk)]

include ha in
lemma mem_eval_weightFiltration_iff (hX : X.IsMHS h) (e : TensorExpr) :
    ∀ k v, v ∈ (X.eval e).W h k ↔ ∀ i, k < tensorWeights e a i → v i = 0 := by
  induction e with
  | x =>
    rw [RSys.eval_x]
    exact ha
  | one =>
    rw [RSys.eval_one]
    exact mem_unit_weightFiltration_iff
  | plus e f he hf =>
    rw [RSys.eval_plus]
    exact mem_sum_weightFiltration_iff he hf
  | tens e f he hf =>
    rw [RSys.eval_tens]
    exact mem_tens_weightFiltration_iff he hf (hX.eval _) (hX.eval _)
  | dual e he =>
    rw [RSys.eval_dual]
    exact mem_dual_weightFiltration_iff he (hX.eval _)

end Fibers

namespace ComparisonFamily

variable {X : Type} {U : Set X} {P : ComparisonFamily U n} {Q : ComparisonFamily U m}

lemma HasCoordinateWeights.pullback (ha : P.HasCoordinateWeights a) {Y : Type} {V : Set Y}
    {f : Y → X} (hf : Set.MapsTo f V U) :
    (P.pullback (V := V) f).HasCoordinateWeights a :=
  fun _ hy => ha _ (hf hy)

lemma hasCoordinateWeights_unit : (unit U).HasCoordinateWeights (fun _ => 0) := by
  intro x hx
  rw [fiber_unit]
  exact mem_unit_weightFiltration_iff

lemma HasCoordinateWeights.directSum (ha : P.HasCoordinateWeights a) (hb : Q.HasCoordinateWeights b) :
    (P.directSum Q).HasCoordinateWeights (Sum.elim a b) := by
  intro x hx
  rw [fiber_directSum]
  exact mem_sum_weightFiltration_iff (ha x hx) (hb x hx)

lemma HasCoordinateWeights.tensor (ha : P.HasCoordinateWeights a) (hb : Q.HasCoordinateWeights b)
    (hP : ∀ x ∈ U, (P.fiber x).IsMHS id)
    (hQ : ∀ x ∈ U, (Q.fiber x).IsMHS id) :
    (P.tensor Q).HasCoordinateWeights (fun i => a i.1 + b i.2) := by
  intro x hx
  rw [fiber_tensor]
  exact mem_tens_weightFiltration_iff (ha x hx) (hb x hx) (hP x hx) (hQ x hx)

lemma HasCoordinateWeights.dual (ha : P.HasCoordinateWeights a) (hP : ∀ x ∈ U, (P.fiber x).IsMHS id) :
    P.dual.HasCoordinateWeights (fun i => -a i) := by
  intro x hx
  rw [fiber_dual]
  exact mem_dual_weightFiltration_iff (ha x hx) (hP x hx)

lemma HasCoordinateWeights.eval (ha : P.HasCoordinateWeights a) (hP : ∀ x ∈ U, (P.fiber x).IsMHS id)
    (e : TensorExpr) : (P.eval e).HasCoordinateWeights (tensorWeights e a) := by
  intro x hx
  rw [fiber_eval]
  exact mem_eval_weightFiltration_iff (ha x hx) (hP x hx) e

end ComparisonFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods
