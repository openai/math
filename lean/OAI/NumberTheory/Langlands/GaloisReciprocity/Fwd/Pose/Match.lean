module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Matching focused cuts

Given an abstract loss in focusing a cut into a passive reading, pass to the
relation `Match` of being closely predictable in both directions. A lattice
isometry between sublattices.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

variable {L M : Type*} [Lattice L] [Ranked L] [Lattice M] [Ranked M]

/-- Focusing. No continuity required. -/
structure Focus (f : L → M → ℝ) : Prop where
  nn (x a) : 0 ≤ f x a
  cap (x a) : rk a ≤ rk x + f x a
  loss_submod (x y a b) :
    f (x ⊔ y) (a ⊔ b) + f (x ⊓ y) (a ⊓ b) ≤ f x a + f y b

/-- Cost of a prediction (nonnegative if `Focus f`). -/
def error (f : L → M → ℝ) (x : L) (a : M) := rk x - rk a + 2 * f x a

/-- Small error up to small changes on the left (left argument may be discontinuous). -/
def Match (f : L → M → ℝ) (x : L) (a : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y, rdist x y + error f y a ≤ ε

namespace Focus

variable {f : L → M → ℝ} (h : Focus f) {x y : L} {a b : M}
include h

lemma rk_le (x a) : |rk x - rk a| ≤ error f x a := by
  rw [abs_le, error]
  constructor <;> linarith only [h.cap x a,h.nn x a]

lemma nonneg (x a) : 0 ≤ error f x a := (abs_nonneg _).trans (h.rk_le x a)

lemma submod (x y a b) :
    error f (x ⊔ y) (a ⊔ b) + error f (x ⊓ y) (a ⊓ b) ≤
      error f x a + error f y b := by
  unfold error
  linear_combination rk_sup_add_rk_inf x y - rk_sup_add_rk_inf a b + 2 * h.loss_submod x y a b

lemma triangle (x y a) : rdist x y ≤ error f x a + error f y a := by
  have d₁ := (abs_le.mp (h.rk_le (x ⊔ y) a)).2
  have d₂ := (abs_le.mp (h.rk_le (x ⊓ y) a)).1
  have sm := h.submod x y a a
  rw [sup_idem, inf_idem] at sm
  rw [rdist_eq]
  linarith

lemma match_rank (hx : Match f x a) : rk x = rk a := by
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add ?_))
  intro ε he
  obtain ⟨y,hy⟩ := hx ε he
  rw [zero_add]
  exact (abs_sub_le (rk x) (rk y) (rk a)).trans
    ((add_le_add (abs_rk_sub_le_rdist _ _) (h.rk_le _ _)).trans hy)

lemma rdist_match (hx : Match f x a) (y) : rdist x y ≤ error f y a := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨z,hz⟩ := hx ε he
  linarith [h.triangle z y a, rdist_triangle x z y]

/-- Containment of genuinely descended readings detected by loss. -/
lemma gap_match (hx : Match f x a) (y : L) : gap x y ≤ f y a := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨z,hz⟩ := hx ε he
  have sm := h.loss_submod z y a a
  rw [sup_idem, inf_idem] at sm
  have hy := gap_triangle x z y
  rw [error] at hz
  change gap x y ≤ gap x z + (rk z - rk (z ⊓ y)) at hy
  linarith only [hz, hy, sm, gap_le_rdist x z,
    h.cap (z ⊓ y) a, h.nn (z ⊔ y) a,h.nn z a]

lemma match_inf (hx : Match f x a) (hy : Match f y b) : Match f (x ⊓ y) (a ⊓ b) := by
  intro ε he
  obtain ⟨u,hu⟩ := hx _ (half_pos he)
  obtain ⟨v,hv⟩ := hy _ (half_pos he)
  refine ⟨u ⊓ v, ?_⟩
  linarith [rdist_sup_add_rdist_inf x y u v, h.submod u v a b,
    h.nonneg (u ⊔ v) (a ⊔ b), rdist_nonneg (x ⊔ y) (u ⊔ v)]

lemma match_sup (hx : Match f x a) (hy : Match f y b) : Match f (x ⊔ y) (a ⊔ b) := by
  intro ε he
  obtain ⟨u,hu⟩ := hx _ (half_pos he)
  obtain ⟨v,hv⟩ := hy _ (half_pos he)
  refine ⟨u ⊔ v, ?_⟩
  linarith [rdist_sup_add_rdist_inf x y u v, h.submod u v a b,
    h.nonneg (u ⊓ v) (a ⊓ b), rdist_nonneg (x ⊓ y) (u ⊓ v)]

lemma match_gap (hx : Match f x a) (hy : Match f y b) : gap x y = gap a b := by
  rw [gap, h.match_rank hx, h.match_rank (h.match_inf hx hy), gap]

lemma match_rdist (hx : Match f x a) (hy : Match f y b) : rdist x y = rdist a b := by
  rw [rdist, h.match_gap hx hy, h.match_gap hy hx, rdist]

lemma match_le (hx : Match f x a) (hy : Match f y b) : x ≤ y ↔ a ≤ b := by
  rw [← gap_eq_zero, h.match_gap hx hy, gap_eq_zero]

lemma match_eq (hx : Match f x a) (hy : Match f y b) : x = y ↔ a = b := by
  rw [← rdist_eq_zero, h.match_rdist hx hy, rdist_eq_zero]

/-- Evaluate two approximately complementary predictions. -/
lemma pair_bound {u} (hx : x ≤ u) (hy : y ≤ u) (hr : rk u ≤ rk a + rk b) :
    error f x a ≤ rk (x ⊓ y) + 2 * (f x a + f y b) := by
  have := h.nonneg y b
  rw [error] at this ⊢
  linear_combination rk_mono (sup_le hx hy) - rk_sup_add_rk_inf x y + hr + this

lemma exists_match [MetricSpace L] [RankMetric L] [CompleteSpace L]
    (approx : ∀ ε : ℝ, 0 < ε → ∃ x, error f x a ≤ ε) :
    ∃ x, Match f x a := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy using fun n => approx (r n) (by unfold r; positivity)
  have hc : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨n,fun i hi j hj => ?_⟩
    rw [dist_eq_rdist]
    have ai : r i < ε/2 := hn i hi
    have aj : r j < ε/2 := hn j hj
    linarith [h.triangle (y i) (y j) a, hy i, hy j]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun ε he => ?_⟩
  have ht : Tendsto (fun n => dist x (y n) + r n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).dist hx).add hr
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds he)).exists
  refine ⟨y n, ?_⟩
  rw [← dist_eq_rdist]
  exact (add_le_add le_rfl (hy n)).trans hn

end Focus

namespace Match

variable {f : L → M → ℝ} {x : L} {a : M}

lemma of_exact (hr : rk x = rk a) (hf : f x a = 0) : Match f x a := by
  refine fun ε he => ⟨x,?_⟩
  simpa [error, hr, hf] using he.le

/-- Matching preserved by compatible embeddings scaling rank. -/
lemma map {L' M' : Type*} [Lattice L'] [Ranked L'] [Lattice M'] [Ranked M']
    {g : L' → M' → ℝ} (h : Match f x a)
    (s : L → L') (a' : M') {c : ℝ} (hc : 0 < c)
    (hr : ∀ y, rk (s y) = c * rk y) (hd : ∀ y, rdist (s x) (s y) ≤ c * rdist x y)
    (hr' : rk a' = c * rk a) (hg : ∀ y, g (s y) a' ≤ c * f y a) :
    Match g (s x) a' := by
  intro ε he
  obtain ⟨y,hy⟩ := h _ (div_pos he hc)
  rw [le_div_iff₀' hc, error] at hy
  refine ⟨s y,?_⟩
  rw [error, hr, hr']
  linear_combination hy + hd y + 2 * hg y

end Match

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
