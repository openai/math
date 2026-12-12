module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Packing in a finite-dimensional real normed space

Finitary versions convenient in estimates.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Packing

open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}

/-- A finite packing in a closed ball. -/
theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)

/-- Packing bound for arbitrary sets. -/
theorem ncard_le (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : s.Pairwise fun x y => r ≤ dist (f x) (f y)) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  have h (t : Finset α) (ht : (t : Set α) ⊆ s) := card_le hr hR t f c
    (fun x hx => hb x (ht hx)) (hs.mono ht)
  rcases s.finite_or_infinite with hfin | hinf
  · refine ⟨hfin, ?_⟩
    simpa [Set.ncard_eq_toFinset_card s hfin] using h hfin.toFinset (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / r) ^ Module.finrank ℝ E)
    obtain ⟨t, ht, rfl⟩ := hinf.exists_subset_card_eq n
    exact False.elim ((h _ ht).not_gt hn)

/-- An internal net. -/
theorem exists_net (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧
      (t.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E ∧
      ∀ x ∈ s, ∃ y ∈ t, dist (f x) (f y) < r := by
  classical
  let pack := {t : Finset α | (t : Set α) ⊆ s ∧
    (t : Set α).Pairwise (fun x y => r ≤ dist (f x) (f y))}
  have bound (t) (ht : t ∈ pack) :=
    card_le hr hR t f c (fun x hx => hb x (ht.1 hx)) ht.2
  have b : BddAbove (Finset.card '' pack) :=
    ⟨_, Set.forall_mem_image.mpr fun t ht => Nat.le_floor (bound t ht)⟩
  obtain ⟨t, ht, eq⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨∅, by simp [pack]⟩) b
  refine ⟨t, ht.1, bound t ht, ?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ t := fun hm => hr.not_ge (by simpa using h x hm)
  have ins : insert x t ∈ pack := by
    simp only [pack, Set.mem_ofPred_eq, Finset.coe_insert, Set.pairwise_insert]
    exact ⟨Set.insert_subset hx ht.1, ht.2, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have := le_csSup b (Set.mem_image_of_mem Finset.card ins)
  rw [← eq, Finset.card_insert_of_notMem hx'] at this
  exact Nat.not_succ_le_self _ this

end OAI.NumberTheory.Transcendence.Packing
