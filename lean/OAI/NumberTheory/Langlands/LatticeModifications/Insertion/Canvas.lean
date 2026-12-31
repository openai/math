module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.MaxTie
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Grid
import Mathlib.Tactic.Linarith

/-!
# A canvas for unary and contact insertion

Fixed numerical data common to many site grids of shifted tropical
offers (Paper 4, modification of `force:ties`, `force:meter`). Color =
(vertex, index); a single vertex works for ordinary ties, while in
contact we want the vertices of a simplex. The price term common to
a vertex (bias) can then reflect the normal depth. Near a charged
chamber, the number of near-minimal colors saturates `MaxTie`, all
the vertices occur and their biases are near one another. Moreover the
meter comparison to the bid in every chunk follows from a trichotomy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

structure Canvas (J C V I : Type*) where
  label : C ≃ V × I
  T : V → I → ℝ
  d : ℕ
  ε : ℝ
  τ : ℝ
  /-- Chunk scale -/
  σ : ℝ
  /-- Perturbation step -/
  δ : ℝ

namespace Canvas

variable {J C V I : Type*} (P : Canvas J C V I)

def branch (b : V → ℝ) (x : V → I → ℝ) (c : C) : ℝ :=
  P.σ * (b (P.label c).1 + (x (P.label c).1 (P.label c).2 - P.T (P.label c).1 (P.label c).2))

lemma branch_label (b : V → ℝ) (x : V → I → ℝ) (v : V) (i : I) :
    P.branch b x (P.label.symm (v, i)) = P.σ * (b v + (x v i - P.T v i)) := by
  simp [branch]

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]

def grid (b : V → ℝ) (x : V → I → ℝ) : Grid J C :=
  Shift.grid J P.δ (P.branch b x)

lemma cost_label (b : V → ℝ) (x : V → I → ℝ) (j : J) (v : V) (i : I) :
    (P.grid b x).cost j (P.label.symm (v, i)) =
      P.σ * (b v + (x v i - P.T v i)) + P.δ * Shift.weight j (P.label.symm (v, i)) := by
  simp [grid, Shift.grid, branch_label]

/-- Conditions permitting the shift. -/
structure Small : Prop where
  sigma : 0 < P.σ
  tau : 0 ≤ P.τ
  step : 2*P.τ < P.δ
  room : P.δ * (Fintype.card J * Fintype.card C) + P.τ ≤ P.σ * P.ε

variable {P} {x : V → I → ℝ} {b : V → ℝ} {j : J}

omit [LinearOrder J] [LinearOrder C] in
lemma Small.step_nonneg (h : P.Small) : 0 ≤ P.δ :=
  (mul_nonneg (by norm_num) h.tau).trans h.step.le

lemma Small.cost_bounds (h : P.Small) (b : V → ℝ) (x : V → I → ℝ) (j : J) (v : V) (i : I) :
    P.σ * (b v + (x v i - P.T v i)) ≤ (P.grid b x).cost j (P.label.symm (v, i)) ∧
    (P.grid b x).cost j (P.label.symm (v, i)) + P.τ ≤
      P.σ * (b v + (x v i - P.T v i) + P.ε) := by
  rw [mul_add _ _ P.ε, ← branch_label]
  obtain ⟨lo, hi⟩ := Shift.bounds h.step_nonneg (P.branch b x) j (P.label.symm (v, i))
  refine ⟨lo, (add_le_add hi (le_refl P.τ)).trans ?_⟩
  rw [add_assoc]
  exact add_le_add le_rfl h.room

variable [Nonempty C]

lemma Small.of_close (h : P.Small) {v i}
    (hc : P.label.symm (v, i) ∈ (P.grid b x).close P.τ j)
    (w : V) (k : I) :
    b v + (x v i - P.T v i) ≤ b w + (x w k - P.T w k) + P.ε := by
  apply le_of_mul_le_mul_left _ h.sigma
  refine (h.cost_bounds b x j v i).1.trans ?_
  refine (Grid.mem_close.mp hc).trans ?_
  exact (add_le_add ((P.grid b x).bid_le ..) le_rfl).trans (h.cost_bounds b x j w k).2

variable [Fintype V] [Fintype I]

lemma Small.near_of_close (h : P.Small) {v i}
    (hc : P.label.symm (v, i) ∈ (P.grid b x).close P.τ j) :
    (v, i) ∈ Forest.near P.T x P.ε := by
  refine (Forest.mem_near v i).mpr fun k ↦ ?_
  have := h.of_close hc v k
  rwa [add_assoc, add_le_add_iff_left] at this

lemma Small.colors_subset (h : P.Small) (b : V → ℝ) (x : V → I → ℝ) :
    (colors ((P.grid b x).close P.τ)).map P.label.toEmbedding ⊆ Forest.near P.T x P.ε := by
  rintro ⟨v, i⟩ hm
  obtain ⟨c, hc, e⟩ := Finset.mem_map.mp hm
  obtain ⟨j, hc⟩ := (mem_colors c).mp hc
  exact h.near_of_close (j := j) (b := b)
    (by rwa [← e, Equiv.coe_toEmbedding, Equiv.symm_apply_apply])

/-- The maximal close colors occur. -/
def Hit (P : Canvas J C V I) (b : V → ℝ) (x : V → I → ℝ) : Prop :=
  Chamber P.d ((P.grid b x).close P.τ)

variable [Nonempty I] [Nonempty V] [LinearOrder I] {K : ℝ}
  {Node : Type*} {F : Forest I Node} {ready : Node → I → Prop}

/-- Hypotheses connecting the grid and forest. -/
structure Test (P : Canvas J C V I) (F : Forest I Node) (K : ℝ) (x : V → I → ℝ)
    (ready : Node → I → Prop) : Prop where
  small : P.Small
  dim : P.d + 1 = F.r + Fintype.card V
  forest : F.Test P.T P.ε K x ready

namespace Test

variable (h : P.Test F K x ready)
include h

lemma regular (b : V → ℝ) : (P.grid b x).Regular P.d P.τ where
  nonneg := h.small.tau
  sorted := Shift.sorted h.small.tau h.small.step (P.branch b x)
  card_le := by
    rw [h.dim, ← Finset.card_map P.label.toEmbedding]
    exact (Finset.card_le_card (h.small.colors_subset _ _)).trans h.forest.card_near

variable [Nonempty J]

lemma colors_eq (hh : P.Hit b x) :
    (colors ((P.grid b x).close P.τ)).map P.label.toEmbedding = Forest.near P.T x P.ε :=
  Finset.eq_of_subset_of_card_le (h.small.colors_subset _ _) (by
    rw [Finset.card_map, Chamber.card_eq hh, h.dim]
    exact h.forest.card_near)

lemma full (hh : P.Hit b x) :
    (Forest.near P.T x P.ε).card = F.r + Fintype.card V := by
  rw [← h.colors_eq hh, Finset.card_map, Chamber.card_eq hh, h.dim]

lemma bias (hh : P.Hit b x) (v : V) :
    ∃ i, ∀ w, b v ≤ b w + P.T v i := by
  obtain ⟨i, hi⟩ := Forest.exists_near (T := P.T) (x := x) h.forest.hier.nonneg v
  rw [← h.colors_eq hh] at hi
  obtain ⟨c, hc, e⟩ := Finset.mem_map.mp hi
  obtain ⟨j, hc⟩ := (mem_colors c).mp hc
  have hm : P.label.symm (v, i) ∈ (P.grid b x).close P.τ j := by
    rwa [← e, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  refine ⟨i, fun w ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.forest.unit w
  linarith only [hk, h.forest.values v i, h.small.of_close hm w k,
    h.forest.hier.large w k, h.forest.hier.nonneg]

omit [Nonempty J] [Nonempty V] [Nonempty I] [Fintype I] in
/-- The bias by itself would price high in any chunk at any vertex.
More precisely, if the coordinate of index `k` has value zero, an offer
winning this vertex can be at least the indicated amount cheaper. -/
lemma bid_low (b : V → ℝ) (v : V) {k : I} (hk : x v k = 0) (j : J) :
    (P.grid b x).bid j ≤ P.σ * (b v - P.T v k / 2) := by
  calc
    _ ≤ (P.grid b x).cost j (P.label.symm (v, k)) + P.τ :=
      ((P.grid b x).bid_le ..).trans (le_add_of_nonneg_right h.small.tau)
    _ ≤ P.σ * (b v + (x v k - P.T v k) + P.ε) := (h.small.cost_bounds ..).2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith only [hk, h.forest.hier.large v k, h.forest.hier.nonneg]) h.small.sigma.le

/-- The trichotomy for pricing index `i`.

Use the node returned as approximation for the worker estimate. If
a color of the index is even close then the node has index `i` itself,
so price the branch with its coordinate value. If the node has index
later than `i`, the estimate should raise the worker fee above even the
zero-markup vertex bias (which dominates all the bids by `bid_low`).
Finally if it has index earlier than `i`, it is a terminal zero-value
node; the fee loss can be of order `T v i`, which should be absorbed
since even the earlier coordinate is bidding (use `bid_low` again).

Cost language here is motivation; the lemma only finds the node. -/
lemma for_meter (hh : P.Hit b x) (i : I) :
    ∃ n, ready n (F.idx n) ∧
      (i ≤ F.idx n → ready n i) ∧
      (∃ w, ∀ v, x v (F.idx n) ≤ K * P.T w (F.idx n)) ∧
      (∀ j v, P.label.symm (v, i) ∈ (P.grid b x).close P.τ j → F.idx n = i) ∧
      (F.idx n < i → F.dim n = 0 ∧ ∀ v, x v (F.idx n) = 0) := by
  obtain ⟨z, z0, rz, upper, cover⟩ := h.forest.maximal (h.full hh)
  have hK : 0 ≤ K := zero_le_one.trans h.forest.hier.K_one
  rcases le_or_gt i (F.idx z) with le|gt

  · obtain ⟨n, hi, _, ri, r, w, hw⟩ := cover i le
    refine ⟨n, r, fun _ ↦ ri, ⟨w, fun v ↦ ?_⟩, fun j v hc ↦ ?_, fun lt ↦ (lt.not_ge hi).elim⟩
    · have bnd := (h.forest.near_low hw).le
      exact (h.forest.compare r bnd v).trans (mul_le_mul_of_nonneg_left bnd hK)
    · exact le_antisymm (h.forest.idx_le_of_near (h.small.near_of_close hc) ri) hi
  · have zero := h.forest.last rz z0
    refine ⟨z, rz, fun le ↦ (gt.not_ge le).elim, ⟨Classical.ofNonempty, fun v ↦ ?_⟩,
      fun j v hc ↦ ?_, fun _ ↦ ⟨z0, zero⟩⟩
    · rw [zero v]
      exact mul_nonneg hK (h.forest.hier.pos ..).le
    · exact (gt.not_ge (upper _ (h.small.near_of_close hc))).elim

end Test
end Canvas
end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
