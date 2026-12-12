module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Mass arguments for finite menus

For a family of opens in a noetherian space, if any finite set is contained
in some member of the family, then for **any finitely additive mass function**
on subsets there is a member covering all but ε mass (`choose_open`).
There is even a finite subfamily in which, for each such mass function,
we can find such an open. This strengthening uses a general compactness
lemma on the mass functions (`finite_test`).

We use this with right integral points and left affine charts in constructing
the p-adic bridge.
-/

public section
noncomputable section

open Set TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Exponential.Peak

variable {X Y : Type*}

/-- Conditions on a mass function: finitely additive, values in [0,1]. -/
@[expose] def Mass (μ : Set X → ℝ) : Prop :=
  (∀ s, μ s ∈ Icc 0 1) ∧
  (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t)

namespace Mass

variable {μ : Set X → ℝ} (h : Mass μ)

include h

lemma nonneg (s) : 0 ≤ μ s := (h.1 s).1

lemma le_one (s) : μ s ≤ 1 := (h.1 s).2

lemma union {s t} (d : Disjoint s t) : μ (s ∪ t) = μ s + μ t := h.2 _ _ d

lemma empty : μ ∅ = 0 := by
  simpa using h.union (disjoint_empty ∅)

lemma split (s t) : μ s = μ (s \ t) + μ (s ∩ t) := by
  rw [← h.union disjoint_sdiff_inter, sdiff_union_inter]

lemma mono : Monotone μ := by
  intro s t st
  rw [h.split t s, inter_eq_self_of_subset_right st]
  exact le_add_of_nonneg_left (h.nonneg _)

lemma union_add_inter (s t) : μ (s ∪ t) + μ (s ∩ t) = μ s + μ t := by
  rw [h.split (s ∪ t) t, union_sdiff_right, union_inter_cancel_right,
    add_right_comm, ← h.split]

lemma union_le (s t) : μ (s ∪ t) ≤ μ s + μ t := by
  rw [← h.union_add_inter]
  exact le_add_of_nonneg_right (h.nonneg _)

lemma sdiff_triangle (s t u) : μ (s \ u) ≤ μ (s \ t) + μ (t \ u) :=
  le_trans (h.mono (by
    intro x hx
    by_cases ht : x ∈ t
    · exact Or.inr ⟨ht, hx.2⟩
    · exact Or.inl ⟨hx.1, ht⟩)) (h.union_le ..)

lemma map (f : X → Y) : Mass (fun s => μ (f ⁻¹' s)) :=
  ⟨fun _ => h.1 _, fun _ _ d => h.union (d.preimage f)⟩

lemma restrict (s : Set X) : Mass (fun t : Set s => μ (Subtype.val '' t)) :=
  ⟨fun _ => h.1 _, fun t t' d => by
    beta_reduce
    rw [image_union]
    exact h.union (disjoint_image_of_injective Subtype.val_injective d)⟩

omit h

theorem compact : IsCompact {μ : Set X → ℝ | Mass μ} := by
  unfold Mass
  rw [Set.ofPred_and]
  refine IsCompact.inter_right ?_ ?_
  · simpa [Set.pi] using
      isCompact_univ_pi (fun _ : Set X => show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _) ((continuous_apply s).add
        (continuous_apply t))

theorem finite_test {ε : ℝ} (bad : Y → Set X)
    (hb : ∀ (ν : Set X → ℝ), Mass ν → ∃ i, ν (bad i) < ε) :
    ∃ l : Finset Y, ∀ (ν : Set X → ℝ), Mass ν → ∃ i ∈ l, ν (bad i) < ε := by
  obtain ⟨l, hl⟩ := compact.elim_finite_subcover (fun i => {ν | ν (bad i) < ε})
    (fun _ => isOpen_lt (continuous_apply _) continuous_const)
    (fun ν hν => mem_iUnion.mpr (hb ν hν))
  refine ⟨l, fun ν hν => ?_⟩
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hl hν)
  exact ⟨i, hi, h⟩

lemma empirical [Finite Y] (f : Y → X) :
    Mass (fun s => (f ⁻¹' s).ncard / (Nat.card Y : ℝ)) := by
  apply map (μ := fun s => s.ncard / (Nat.card Y : ℝ))
  constructor
  · refine fun s => ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast s.ncard_le_card) (by positivity)
  · intro s t d
    beta_reduce
    rw [ncard_union_eq d, Nat.cast_add, add_div]

include h

/-- Obtain near-supremum in any nonempty family. -/
lemma near {ε : ℝ} (he : 0 < ε) (p : Set X → Prop) (hp : ∃ s, p s) :
    ∃ s, p s ∧ ∀ t, p t → μ t < μ s + ε := by
  have bn : BddAbove (μ '' {s | p s}) :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact h.le_one s⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsup⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image μ (show {s | p s}.Nonempty from hp))
    (sub_lt_self _ he)
  exact ⟨s, hs, fun t ht => lt_of_le_of_lt (le_csSup bn ⟨t, ht, rfl⟩) (sub_lt_iff_lt_add.mp hsup)⟩

theorem small_of_disjoint [Infinite Y] {ε : ℝ} (he : 0 < ε)
    (sets : Y → Set X) (d : Pairwise (Function.onFun Disjoint sets)) :
    ∃ y, μ (sets y) < ε := by
  classical
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := h.near he (fun s => ∃ l : Finset Y, s = ⋃ y ∈ l, sets y)
    ⟨_, ∅, rfl⟩
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset l
  have dis : Disjoint (sets y) (⋃ i ∈ l, sets i) :=
    disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun hi =>
      d (ne_of_mem_of_not_mem hi hy).symm
  specialize hl _ ⟨insert y l, rfl⟩
  rw [Finset.set_biUnion_insert, h.union dis, add_comm] at hl
  exact ⟨_, lt_of_add_lt_add_left hl⟩

variable [TopologicalSpace X] [NoetherianSpace X]

private theorem piece (p : Y → Set X) (op : ∀ i, IsOpen (p i))
    (hp : ∀ l : Finset X, ∃ i, ↑l ⊆ p i)
    (S : Closeds X) (l : Finset X) (ε : ℝ) (he : 0 < ε) :
    ∃ i, ↑l ⊆ p i ∧ μ ((S : Set X) \ p i) < ε := by
  classical
  induction S using WellFoundedLT.induction generalizing l ε with
  | ind S ih =>
    rcases (S : Set X).eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · obtain ⟨i, hi⟩ := hp l
      exact ⟨i, hi, by rw [hS, empty_sdiff, h.empty]; exact he⟩
    let s : Set X := S
    obtain ⟨t, ⟨cl, sub, miss⟩, near⟩ := h.near (half_pos he)
      (fun t => IsClosed t ∧ t ⊆ s ∧ x ∉ t)
      ⟨∅, isClosed_empty, empty_subset _, notMem_empty _⟩
    have lt : (⟨t, cl⟩ : Closeds X) < S := ⟨sub, fun h => miss (h hx)⟩
    obtain ⟨i, hi, ht⟩ := ih _ lt (insert x l) (ε / 2) (half_pos he)
    rw [Finset.coe_insert, insert_subset_iff] at hi
    refine ⟨i, hi.2, ?_⟩
    let u := s \ p i
    have small : μ (t ∩ u) < ε / 2 :=
      lt_of_le_of_lt (h.mono (show t ∩ u ⊆ t \ p i from fun _ hy => ⟨hy.1, hy.2.2⟩)) ht
    have ub := near (t ∪ u) ⟨cl.union (S.isClosed.sdiff (op i)),
      union_subset sub sdiff_subset, fun h => h.elim miss (fun k => k.2 hi.1)⟩
    change μ u < ε
    linarith [h.union_add_inter t u]

theorem choose_open (p : Y → Set X) (op : ∀ i, IsOpen (p i))
    (hp : ∀ l : Finset X, ∃ i, ↑l ⊆ p i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ i, μ (p i)ᶜ < ε := by
  simpa [Set.sdiff_eq] using h.piece p op hp ⊤ ∅ _ he

omit h

/-- Variant for an arbitrary point-set mapping to X, provided open
covers pull back to covers refinable by finitely many "domains." Then
we can find p i whose preimage even contains a finite union of domains
covering all but mass ε. -/
theorem choose_preimage (p : Y → Set X) (op : ∀ i, IsOpen (p i))
    (hp : ∀ l : Finset X, ∃ i, ↑l ⊆ p i)
    {Z : Type*} {ν : Set Z → ℝ} (hn : Mass ν) (f : Z → X) (s : Set Z) (dom : Set Z → Prop)
    (refine_cover : ∀ c : Finset (Opens X), (∀ x : X, ∃ U ∈ c, x ∈ U) →
      ∃ d : Finset (Set Z), (∀ z ∈ s, ∃ S ∈ d, z ∈ S) ∧
        (∀ S ∈ d, dom S ∧ ∃ U ∈ c, ∀ z ∈ S, f z ∈ U))
    {ε : ℝ} (he : 0 < ε) :
    ∃ i, ∃ b : Finset (Set Z), ν (s \ ⋃ S ∈ b, S) < ε ∧
      ∀ S ∈ b, dom S ∧ S ⊆ f ⁻¹' p i := by
  classical
  obtain ⟨l, hl⟩ := finite_test (fun i => (p i)ᶜ)
    (fun _ h => h.choose_open p op hp he)
  let u (x : X) : Opens X := ⟨_, isOpen_biInter_finset
    (s := l.filter (fun i => x ∈ p i)) (fun i _ => op i)⟩
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover (fun x => (u x : Set X))
    (fun x => (u x).isOpen) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2⟩)
  obtain ⟨d, cov, refd⟩ := refine_cover (a.image u) fun x => by
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (ha (mem_univ x))
    exact ⟨_, Finset.mem_image_of_mem _ hy, hyx⟩
  have at_point (z : Z) : ∃ x, z ∈ s →
      ∀ i ∈ l, x ∈ p i → ∃ S ∈ d, z ∈ S ∧ S ⊆ f ⁻¹' p i := by
    by_cases hz : z ∈ s
    · obtain ⟨S, hS, hm⟩ := cov z hz
      obtain ⟨U, hU, hsub⟩ := (refd S hS).2
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hU
      refine ⟨x, fun _ i hi hx => ⟨_, hS, hm, fun y hy => ?_⟩⟩
      exact mem_iInter₂.mp (hsub y hy) i (Finset.mem_filter.mpr ⟨hi, hx⟩)
    · exact ⟨f z, fun h => (hz h).elim⟩
  choose g hg using at_point
  obtain ⟨i, hi, ok⟩ := hl _ (hn.map g)
  let b := d.filter (· ⊆ f ⁻¹' p i)
  refine ⟨i, b, lt_of_le_of_lt (hn.mono ?_) ok, fun S hS => ?_⟩
  · intro z hz he
    obtain ⟨S, hS, hin, hsub⟩ := hg z hz.1 i hi he
    exact hz.2 (mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨hS, hsub⟩, hin⟩)
  · obtain ⟨hs, h⟩ := Finset.mem_filter.mp hS
    exact ⟨(refd S hs).1, h⟩

end Mass
end OAI.NumberTheory.Transcendence.Exponential.Peak
