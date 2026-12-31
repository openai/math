module

public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Products of distances

Elementary estimates used for arithmetic tubes. We use raw distance
products (so **small** means deep).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Topology

section Metric

variable {S : Type} [MetricSpace S]

/-- Product of distances. -/
def prodDist (A : Finset S) (x : S) : ℝ := ∏ a ∈ A, dist x a

lemma prodDist_nonneg (A : Finset S) (x : S) : 0 ≤ prodDist A x :=
  Finset.prod_nonneg fun _ _ ↦ dist_nonneg

/-- `a` belongs to `A` and is nearest to `x`. -/
def Nearest (A : Finset S) (x a : S) : Prop :=
  a ∈ A ∧ ∀ b ∈ A, dist x a ≤ dist x b

variable {A : Finset S} {x y a : S}

lemma exists_nearest (h : A.Nonempty) (x : S) : ∃ a, Nearest A x a :=
  A.exists_min_image (dist x) h

lemma nearest_self (h : a ∈ A) : Nearest A a a :=
  ⟨h, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩

lemma separated (A : Finset S) :
    ∃ ε > (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, dist a b < ε → a = b := by
  have e : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, dist a b < ε → a = b := by
    apply (eventually_all_finset A).mpr
    intro a _
    apply (eventually_all_finset A).mpr
    intro b _
    by_cases h : a = b
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr h))] with ε hε
    exact fun c => (c.not_ge hε.le).elim
  exact (eventually_mem_nhdsWithin.and e).exists

variable [IsUltrametricDist S]

/-- Moving within the disc reaching out to the nearest root. -/
lemma Nearest.disc (hx : Nearest A x a) (hy : dist y a ≤ dist x a) :
    prodDist A y ≤ prodDist A x := by
  have h : dist y x ≤ dist x a := (dist_triangle_max _ a _).trans
    (max_le hy (dist_comm ..).le)
  apply Finset.prod_le_prod₀ fun _ _ => dist_nonneg
  intro b hb
  exact (dist_triangle_max _ x _).trans (max_le (h.trans (hx.2 b hb)) le_rfl)

lemma nearest_bound (h : A.Nonempty) :
    ∃ C > (0 : ℝ), ∀ x a, Nearest A x a → dist x a ≤ C * prodDist A x := by
  classical
  let w a := prodDist (A.erase a) a
  obtain ⟨m, _, hm⟩ := A.exists_min_image w h
  have pos : 0 < w m := Finset.prod_pos fun b hb =>
    dist_pos.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
  refine ⟨(w m)⁻¹, inv_pos.mpr pos, ?_⟩
  intro x a hx
  rw [le_inv_mul_iff₀ pos, prodDist, ← Finset.prod_erase_mul _ _ hx.1]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  refine (hm a hx.1).trans ?_
  apply Finset.prod_le_prod₀ fun _ _ => dist_nonneg
  intro b hb
  refine (dist_triangle_max _ x _).trans (max_le ?_ le_rfl)
  rw [dist_comm a]
  exact hx.2 b (Finset.mem_erase.mp hb).2

end Metric

section Normed

variable {K : Type} [DenselyNormedField K] [IsUltrametricDist K]
variable {A : Finset K} {r : ℝ} {x : K}

lemma prodDist_le (hr : ∀ a ∈ A, ‖a‖ ≤ r) (hx : ‖x‖ ≤ r) :
    prodDist A x ≤ r ^ A.card := by
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ fun _ _ => dist_nonneg
  intro a ha
  refine (dist_triangle_max _ 0 _).trans ?_
  rw [dist_zero_right, dist_zero_left]
  exact max_le hx (hr a ha)

lemma prodDist_eq (hr : ∀ a ∈ A, ‖a‖ = r) (hx : ‖x‖ ≠ r) :
    prodDist A x = (max ‖x‖ r) ^ A.card := by
  rw [prodDist, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [← hr a ha, ← dist_zero_left a, ← dist_zero_right x]
  apply IsUltrametricDist.dist_eq_max_of_dist_ne_dist
  rwa [dist_zero_right, dist_zero_left, hr a ha]

lemma norm_eq_of_prodDist_lt (hr : ∀ a ∈ A, ‖a‖ = r) (hr' : 0 ≤ r)
    (hx : prodDist A x < r ^ A.card) : ‖x‖ = r := by
  by_contra h
  rw [prodDist_eq hr h] at hx
  exact hx.not_ge (pow_le_pow_left₀ hr' (le_max_right ..) _)

lemma prodDist_near_one (hr : ∀ a ∈ A, ‖a‖ = r) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {c : ℝ} (hc : c < 1) :
    ∃ x, ‖x‖ < 1 ∧ c < prodDist A x := by
  have e : ∀ᶠ r' in 𝓝[<] (1 : ℝ), c < r' ^ A.card :=
    mem_nhdsWithin_of_mem_nhds ((continuous_id'.pow _).continuousAt.eventually
      (lt_mem_nhds (by simpa using hc)))
  obtain ⟨l, hl, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e
  obtain ⟨x, hx, hx'⟩ := DenselyNormedField.lt_norm_lt (α := K) _ _
    (hr0.trans (le_max_left ..)) (max_lt hr1 hl)
  obtain ⟨hx, hx''⟩ := max_lt_iff.mp hx
  refine ⟨x, hx', ?_⟩
  rw [prodDist_eq hr hx.ne', max_eq_left hx.le]
  exact sub ⟨hx'', hx'⟩

end Normed

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
