module

public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree

/-!
# The simultaneous cost of a finite family of polynomial arcs

*Arithmetic estimates* H1b. Measured with the absolute minimum allowed nonnegative slope at
each place; the constant coefficient (zero in application) doesn't count.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open OAI.NumberTheory.Transcendence.Arith Real

variable {I K : Type} [Field K]

@[expose] public section
noncomputable section

def arcGauge (x : I × ℕ → K) (v : AbsoluteValue K ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun j : I × ℕ => log⁺ (v (x j)) / j.2))

/-- Minimal simultaneous slope at one place (for finite `I`). -/
def arcSlope (u : I → Polynomial K) (v : Emb K) : ℝ :=
  arcGauge (fun j => (u j.1).coeff j.2) v.abv

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

def arcCost (u : I → Polynomial K) : ℝ :=
  Emb.mean K (arcSlope u)

end
end

public section

variable {x : I × ℕ → K}

lemma arcGauge_le_iff (hx : (Set.range x).Finite)
    (v : AbsoluteValue K ℝ) (a : ℝ) :
    arcGauge x v ≤ a ↔
      0 ≤ a ∧ ∀ i n, n ≠ 0 → log⁺ (v (x (i, n))) ≤ n * a := by
  have hbd : BddAbove (Set.range fun j => log⁺ (v (x j)) / j.2) := by
    obtain ⟨b, hb⟩ := (hx.image (fun z => log⁺ (v z))).bddAbove
    refine ⟨max b 0, ?_⟩
    rintro _ ⟨⟨i, n⟩, rfl⟩
    by_cases h : n = 0
    · simp [h]
    · exact (div_le_self posLog_nonneg
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)).trans
          (le_max_of_le_left (hb ⟨x (i, n), ⟨_, rfl⟩, rfl⟩))
  rw [arcGauge, csSup_le_iff (hbd.insert 0) (Set.insert_nonempty ..)]
  constructor
  · intro h
    refine ⟨h _ (Set.mem_insert ..), fun i n hn => ?_⟩
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (n : ℝ))]
    exact h _ (Set.mem_insert_of_mem _ (Set.mem_range_self (i, n)))
  · rintro ⟨h, g⟩ b (rfl | ⟨⟨i, n⟩, rfl⟩)
    · exact h
    · by_cases hn : n = 0
      · simpa [hn] using h
      · exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr ((g _ _ hn).trans_eq (mul_comm ..))

lemma arcGauge_nonneg (hx : (Set.range x).Finite) (v : AbsoluteValue K ℝ) :
    0 ≤ arcGauge x v :=
  ((arcGauge_le_iff hx _ _).mp le_rfl).1

open Filter in
lemma arcGauge_support [NumberField K] (hx : (Set.range x).Finite) :
    Function.HasFiniteSupport (fun v : Place K => arcGauge x v.abv) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, log (v.abv z) = 0 :=
    (eventually_all_finite hx).mpr (fun z _ => Place.eventually_log z)
  apply (eventually_cofinite (p := fun v : Place K => arcGauge x v.abv = 0)).mp
  filter_upwards [h] with v hv
  refine le_antisymm ((arcGauge_le_iff hx _ _).mpr ⟨le_rfl, fun i n _ => ?_⟩)
    (arcGauge_nonneg hx _)
  rw [mul_zero, posLog_apply, hv _ (Set.mem_range_self _), max_self]

variable [Finite I] (u : I → Polynomial K)

private lemma coeff_finite :
    (Set.range (fun j : I × ℕ => (u j.1).coeff j.2)).Finite := by
  refine (Set.finite_iUnion fun i => (u i).finite_range_coeff).subset ?_
  rintro _ ⟨⟨i, n⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self n⟩

lemma arcSlope_nonneg (v : Emb K) :
    0 ≤ arcSlope u v :=
  arcGauge_nonneg (coeff_finite u) _

lemma arcSlope_le_iff (v : Emb K) {a : ℝ} (ha : 0 ≤ a) :
    arcSlope u v ≤ a ↔
      ∀ i n, n ≠ 0 → v.abv ((u i).coeff n) ≤ Real.exp (n * a) := by
  rw [arcSlope, arcGauge_le_iff (coeff_finite u), and_iff_right ha]
  refine forall_congr' fun i => forall_congr' fun n => imp_congr_right fun _ => ?_
  rw [posLog_eq_log_max_one (v.abv.nonneg _),
    Real.log_le_iff_le_exp ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left ..)),
    max_le_iff, and_iff_right (Real.one_le_exp (by positivity))]

lemma abv_coeff_le (v : Emb K) (i n) (hn : n ≠ 0) :
    v.abv ((u i).coeff n) ≤ Real.exp (n * arcSlope u v) :=
  (arcSlope_le_iff u v (arcSlope_nonneg ..)).mp le_rfl i n hn

lemma arcSlope_trivial (h : ∀ i, u i = 0 ∨ u i = Polynomial.X) (v : Emb K) :
    arcSlope u v = 0 := by
  refine le_antisymm ((arcSlope_le_iff u v le_rfl).mpr ?_) (arcSlope_nonneg ..)
  intro i n _
  rcases h i with hi | hi
  · simp [hi]
  · simp [hi, Polynomial.coeff_X, apply_ite v.abv]
    split <;> simp

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma arcCost_field :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* K) (x : I × ℕ → F),
      ∀ i n, φ (x (i, n)) = (u i).coeff n :=
  ⟨jointField _, inferInstance, numberField_jointField (coeff_finite u),
    algebraMap _ K, jointRep _, fun _ _ => rfl⟩

private lemma via_field {F : Type} [Field F] [NumberField F]
    (φ : F →+* K) (x : I × ℕ → F)
    (h : ∀ i n, φ (x (i, n)) = (u i).coeff n) :
    (Set.range x).Finite ∧
    HasSum (fun v : Place F => v.weight * arcGauge x v.abv) (arcCost u) ∧
    Emb.light (arcSlope u) := by
  -- As in Arith.AlgHeight.Logs, log_pair
  have hx : (Set.range x).Finite := by
    apply (finiteRange_map_iff φ.injective).mp
    simpa only [← h] using (coeff_finite u)
  have eq : arcSlope u = fun v => arcGauge x (v.comap φ).place.abv := by
    funext v
    rw [arcSlope, Emb.place_abv]
    simp [arcGauge, ← h]
  rw [arcCost, eq, Emb.mean_comp_place φ _ (arcGauge_support hx)]
  exact ⟨hx, Arith.hasSum_finsum ((arcGauge_support hx).mul_right _),
    Emb.light_comp_place φ _ (arcGauge_support hx)⟩

/-- Reading with places of any number field containing the arc coefficients. -/
lemma arcCost_read {F : Type} [Field F] [NumberField F]
    (φ : F →+* K) (x : I × ℕ → F)
    (h : ∀ i n, φ (x (i, n)) = (u i).coeff n) :
    let good (v : Place F) (a : ℝ) :=
      0 ≤ a ∧ ∀ i n, n ≠ 0 → log⁺ (v.abv (x (i, n))) ≤ n * a
    (∃ a : Place F → ℝ, (∀ v b, a v ≤ b ↔ good v b) ∧
      HasSum (fun v => v.weight * a v) (arcCost u)) ∧
    ∀ (b : Place F → ℝ) (B : ℝ), (∀ v, good v (b v)) →
      HasSum (fun v => v.weight * b v) B → arcCost u ≤ B := by
  obtain ⟨hx, hs, -⟩ := via_field u φ x h
  exact ⟨⟨_, fun v => arcGauge_le_iff hx v.abv, hs⟩, fun b _ g sb =>
    hasSum_le (fun v => mul_le_mul_of_nonneg_left ((arcGauge_le_iff hx _ _).mpr (g v))
      v.weight_pos.le) hs sb⟩

lemma light_arcSlope : Emb.light (arcSlope u) := by
  obtain ⟨_, _, _, φ, x, h⟩ := arcCost_field u
  exact (via_field u φ x h).2.2

lemma arcCost_nonneg : 0 ≤ arcCost u := by
  obtain ⟨_, _, _, φ, x, h⟩ := arcCost_field u
  obtain ⟨hx, hs, -⟩ := via_field u φ x h
  exact hasSum_le (fun v => mul_nonneg v.weight_pos.le (arcGauge_nonneg hx _))
    hasSum_zero hs

lemma arcCost_trivial (h : ∀ i, u i = 0 ∨ u i = Polynomial.X) :
    arcCost u = 0 := by
  have : arcSlope u = 0 := funext (arcSlope_trivial u h)
  rw [arcCost, this, map_zero]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
