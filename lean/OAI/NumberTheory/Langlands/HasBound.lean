module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Bornology
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
Bounded functions. Basic API for use with finitely additive means.
-/

public section

namespace OAI.NumberTheory.Langlands

open Set Bornology

variable {α β γ : Type*}

/-- Bounded range. -/
@[expose]
def HasBound [Bornology β] (f : α → β) : Prop :=
  IsBounded (range f)

namespace HasBound

section basic

variable [Bornology β] {f : α → β}

lemma isBounded_range (hf : HasBound f) : IsBounded (range f) := hf

lemma of_range_subset {s : Set β} (hs : IsBounded s) (h : range f ⊆ s) : HasBound f :=
  hs.subset h

lemma of_mem {s : Set β} (hs : IsBounded s) (h : ∀ x, f x ∈ s) : HasBound f :=
  of_range_subset hs (range_subset_iff.mpr h)

lemma const (b : β) : HasBound (fun _ : α ↦ b) :=
  of_mem (isBounded_singleton (x := b)) fun _ ↦ rfl

lemma congr {g : α → β} (hf : HasBound f) (h : ∀ x, f x = g x) : HasBound g :=
  funext h ▸ hf

lemma comp (hf : HasBound f) (g : γ → α) : HasBound (fun x ↦ f (g x)) :=
  of_mem hf fun _ ↦ mem_range_self _

lemma of_finite [Finite α] (f : α → β) : HasBound f :=
  (finite_range f).isBounded

lemma prodMk [Bornology γ] {g : α → γ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ (f x, g x)) :=
  of_mem (hf.isBounded_range.prod hg) fun x ↦ ⟨mem_range_self x, mem_range_self x⟩

protected lemma ite {p : α → Prop} [DecidablePred p] {g : α → β} (hf : HasBound f)
    (hg : HasBound g) : HasBound (fun x ↦ if p x then f x else g x) := by
  refine of_mem (hf.isBounded_range.union hg) fun x ↦ ?_
  split
  · exact Or.inl (mem_range_self x)
  · exact Or.inr (mem_range_self x)

lemma indicator [Zero β] (hf : HasBound f) (s : Set α) : HasBound (s.indicator f) := by
  classical
  exact (hf.ite (p := fun x ↦ x ∈ s) (const 0)).congr fun _ ↦ (indicator_apply _ _ _).symm

end basic

section order

variable [Bornology β] [Preorder β] [IsOrderBornology β] {f g : α → β}

protected lemma bddAbove (hf : HasBound f) : BddAbove (range f) := hf.isBounded_range.bddAbove

protected lemma bddBelow (hf : HasBound f) : BddBelow (range f) := hf.isBounded_range.bddBelow

lemma upper (hf : HasBound f) : ∃ b, ∀ x, f x ≤ b := by
  obtain ⟨b, h⟩ := hf.bddAbove
  exact ⟨b, fun _ ↦ h (mem_range_self _)⟩

lemma lower (hf : HasBound f) : ∃ b, ∀ x, b ≤ f x := by
  obtain ⟨b, h⟩ := hf.bddBelow
  exact ⟨b, fun _ ↦ h (mem_range_self _)⟩

lemma of_le {a b : β} (h₁ : ∀ x, a ≤ f x) (h₂ : ∀ x, f x ≤ b) : HasBound f := by
  apply BddBelow.isBounded
  · exact ⟨a, by rintro _ ⟨x, rfl⟩; exact h₁ x⟩
  · exact ⟨b, by rintro _ ⟨x, rfl⟩; exact h₂ x⟩

lemma mono {h : α → β} (hf : HasBound f) (hg : HasBound g)
    (h₁ : ∀ x, f x ≤ h x) (h₂ : ∀ x, h x ≤ g x) : HasBound h := by
  obtain ⟨_, ha⟩ := hf.lower
  obtain ⟨_, hb⟩ := hg.upper
  exact of_le (fun x ↦ le_trans (ha x) (h₁ x)) (fun x ↦ le_trans (h₂ x) (hb x))

end order

section lattice

variable [Bornology β] [Lattice β] [IsOrderBornology β] {f g : α → β}

protected lemma sup (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ f x ⊔ g x) := by
  obtain ⟨_, ha⟩ := hf.lower
  obtain ⟨_, hb⟩ := hf.upper
  obtain ⟨_, hc⟩ := hg.upper
  exact of_le (fun x ↦ (ha x).trans le_sup_left) (fun x ↦ sup_le_sup (hb x) (hc x))

protected lemma inf (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ f x ⊓ g x) := by
  obtain ⟨_, ha⟩ := hf.upper
  obtain ⟨_, hb⟩ := hf.lower
  obtain ⟨_, hc⟩ := hg.lower
  exact of_le (fun x ↦ inf_le_inf (hb x) (hc x)) (fun x ↦ inf_le_left.trans (ha x))

end lattice

section metric

variable [PseudoMetricSpace β] {f g : α → β}

lemma iff_dist_le (b : β) : HasBound f ↔ ∃ C, ∀ x, dist (f x) b ≤ C := by
  simp only [HasBound, Metric.isBounded_iff_subset_closedBall b, range_subset_iff,
    Metric.mem_closedBall]

lemma dist_le (hf : HasBound f) (b : β) : ∃ C, ∀ x, dist (f x) b ≤ C :=
  (iff_dist_le b).mp hf

lemma of_dist_le {b : β} {C : ℝ} (h : ∀ x, dist (f x) b ≤ C) : HasBound f :=
  (iff_dist_le b).mpr ⟨C, h⟩

protected lemma dist (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ dist (f x) (g x)) := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (hf.isBounded_range.union hg)
  exact of_le (fun _ ↦ dist_nonneg) (fun x ↦ hD (.inl (mem_range_self x)) (.inr (mem_range_self x)))

lemma of_dist (hg : HasBound g) (h : HasBound (fun x ↦ dist (f x) (g x))) : HasBound f := by
  rcases isEmpty_or_nonempty α with he | ⟨⟨a⟩⟩
  · exact of_finite f
  obtain ⟨_, h₁⟩ := hg.dist_le (g a)
  obtain ⟨_, h₂⟩ := h.upper
  exact of_dist_le fun x ↦ (dist_triangle _ _ _).trans (add_le_add (h₂ x) (h₁ x))

end metric

section norm

variable [SeminormedAddCommGroup β] {f g : α → β}

lemma iff_norm_le : HasBound f ↔ ∃ C, ∀ x, ‖f x‖ ≤ C := by
  simp only [iff_dist_le (0 : β), dist_zero_right]

lemma norm_le (hf : HasBound f) : ∃ C, ∀ x, ‖f x‖ ≤ C := iff_norm_le.mp hf

lemma exists_pos_norm_le (hf : HasBound f) : ∃ C > 0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hc, h⟩ := hf.isBounded_range.exists_pos_norm_le
  exact ⟨C, hc, fun _ ↦ h _ (mem_range_self _)⟩

lemma of_norm_le {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : HasBound f := iff_norm_le.mpr ⟨C, h⟩

protected lemma norm (hf : HasBound f) : HasBound (fun x ↦ ‖f x‖) := by
  obtain ⟨_, h⟩ := hf.norm_le
  exact of_le (fun _ ↦ norm_nonneg _) h

lemma mono_norm {k : α → ℝ} (hk : HasBound k) (h : ∀ x, ‖f x‖ ≤ k x) : HasBound f := by
  obtain ⟨_, h'⟩ := hk.upper
  exact of_norm_le fun x ↦ (h x).trans (h' x)

protected lemma add (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ f x + g x) := by
  obtain ⟨_, h⟩ := hf.norm_le
  obtain ⟨_, h'⟩ := hg.norm_le
  exact of_norm_le fun x ↦ (norm_add_le _ _).trans (add_le_add (h x) (h' x))

protected lemma neg (hf : HasBound f) : HasBound (fun x ↦ -f x) :=
  mono_norm hf.norm fun _ ↦ (norm_neg _).le

protected lemma sub (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

protected lemma sum {ι : Type*} {s : Finset ι} {k : ι → α → β}
    (h : ∀ i ∈ s, HasBound (k i)) : HasBound (fun x ↦ ∑ i ∈ s, k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun _ hm ↦ h _ (Finset.mem_insert_of_mem hm)))

end norm

section mul

variable [SeminormedRing β] {f g : α → β}

protected lemma mul (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun x ↦ f x * g x) := by
  obtain ⟨_, hc, h⟩ := hf.exists_pos_norm_le
  obtain ⟨_, h'⟩ := hg.norm_le
  exact of_norm_le fun x ↦ (norm_mul_le _ _).trans
    (mul_le_mul (h x) (h' x) (norm_nonneg _) hc.le)

lemma const_mul (hf : HasBound f) (b : β) : HasBound (fun x ↦ b * f x) :=
  (const b).mul hf

lemma mul_const (hf : HasBound f) (b : β) : HasBound (fun x ↦ f x * b) :=
  hf.mul (const b)

protected lemma pow (hf : HasBound f) (n : ℕ) : HasBound (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end mul

section real

variable {f : α → ℝ}

protected lemma abs (hf : HasBound f) : HasBound (fun x ↦ |f x|) := hf.norm

lemma abs_le (hf : HasBound f) : ∃ C, ∀ x, |f x| ≤ C := hf.norm_le

lemma of_abs_le {C : ℝ} (h : ∀ x, |f x| ≤ C) : HasBound f := of_norm_le h

lemma div_const (hf : HasBound f) (c : ℝ) : HasBound (fun x ↦ f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

end real

end HasBound

end OAI.NumberTheory.Langlands
