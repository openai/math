module

public import OAI.NumberTheory.Langlands.MeanBasic

/-!
Mass of sets and the filter of full-mass sets.
There is no countable additivity. In particular a nonnegative function of
mean zero need *not* be zero almost everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

open Set Filter

variable {α β : Type*} (μ : Mean α) {f g : α → ℝ} {s t : Set α}

@[simp] lemma mass_empty : μ.mass ∅ = 0 := by simp [mass]

@[simp] lemma mass_univ : μ.mass univ = 1 := by simp [mass]

lemma mass_mono (h : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  classical
  apply μ.mono ((HasBound.const _).indicator _) ((HasBound.const _).indicator _)
  intro x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, indicator_of_mem (h hx), le_refl]
  rw [indicator_of_notMem hx, indicator_apply]
  split
  · exact zero_le_one
  · exact le_rfl

lemma mass_nonneg (s : Set α) : 0 ≤ μ.mass s :=
  (μ.mass_empty).symm.trans_le (μ.mass_mono (empty_subset _))

lemma mass_le_one (s : Set α) : μ.mass s ≤ 1 :=
  (μ.mass_mono (subset_univ s)).trans_eq μ.mass_univ

lemma mass_union_add_mass_inter (s t : Set α) :
    μ.mass (s ∪ t) + μ.mass (s ∩ t) = μ.mass s + μ.mass t := by
  unfold mass
  rw [← map_add, ← map_add]
  congr 1
  exact indicator_union_add_inter ..

lemma mass_union (h : Disjoint s t) : μ.mass (s ∪ t) = μ.mass s + μ.mass t := by
  rw [← μ.mass_union_add_mass_inter, disjoint_iff_inter_eq_empty.mp h, μ.mass_empty, add_zero]

lemma mass_union_le (s t : Set α) : μ.mass (s ∪ t) ≤ μ.mass s + μ.mass t := by
  rw [← μ.mass_union_add_mass_inter]
  exact le_add_of_nonneg_right (μ.mass_nonneg _)

lemma mass_compl (s : Set α) : μ.mass sᶜ = 1 - μ.mass s := by
  rw [eq_sub_iff_add_eq, ← μ.mass_union disjoint_compl_left, compl_union_self, μ.mass_univ]

lemma indicator_const (s : Set α) (c : ℝ) : μ (s.indicator fun _ ↦ c) = c * μ.mass s := by
  classical
  rw [mass, ← μ.const_mul]
  exact μ.congr (fun _ ↦ by simp only [indicator_apply, mul_ite, mul_one, mul_zero])

lemma indicator_le (hf : HasBound f) {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) :
    μ (s.indicator f) ≤ c * μ.mass s := by
  rw [← μ.indicator_const]
  apply μ.mono (hf.indicator _) ((HasBound.const _).indicator _)
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx]; exact h x hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

lemma add_indicator_compl (s : Set α) (f : α → ℝ) :
    μ (s.indicator f) + μ (sᶜ.indicator f) = μ f := by
  rw [← μ.add, ← indicator_union_of_disjoint disjoint_compl_right, union_compl_self,
    indicator_univ]

lemma le_mass (hf : HasBound f) {c d : ℝ} (hs : ∀ x ∈ s, f x ≤ c)
    (ht : ∀ x ∉ s, f x ≤ d) : μ f ≤ c * μ.mass s + d * (1 - μ.mass s) := by
  rw [← μ.add_indicator_compl s f, ← μ.mass_compl]
  exact add_le_add (μ.indicator_le hf hs) (μ.indicator_le hf ht)

lemma mass_bind (k : α → Mean β) (s : Set β) :
    (μ.bind k).mass s = μ (fun a ↦ (k a).mass s) := rfl

lemma mass_map (k : α → β) (s : Set β) :
    (μ.map k).mass s = μ.mass (k ⁻¹' s) := by
  classical
  unfold mass
  rw [map_apply]
  exact μ.congr (fun _ ↦ by simp only [indicator_apply, mem_preimage])

lemma mass_dirac (a : α) (s : Set α) :
    (dirac a).mass s = s.indicator (fun _ ↦ 1) a := rfl

lemma mass_mix (ν : Mean α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : Set α) :
    (μ.mix ν ht).mass s = (1 - t) * μ.mass s + t * ν.mass s := rfl

/-- Filter of full-mass sets. -/
def ae : Filter α where
  sets := {s | μ.mass s = 1}
  univ_sets := μ.mass_univ
  sets_of_superset := by
    intro s t hs h
    change μ.mass s = 1 at hs
    exact (μ.mass_le_one _).antisymm (hs.symm.trans_le (μ.mass_mono h))
  inter_sets := by
    intro s t hs ht
    change μ.mass s = 1 at hs
    change μ.mass t = 1 at ht
    refine (μ.mass_le_one _).antisymm ?_
    have e := μ.mass_union_add_mass_inter s t
    rw [hs, ht] at e
    exact le_of_add_le_add_left (e.symm.trans_le (add_le_add_left (μ.mass_le_one _) _))

lemma mem_ae : s ∈ μ.ae ↔ μ.mass s = 1 := Iff.rfl

lemma ae_iff {p : α → Prop} : (∀ᶠ x in μ.ae, p x) ↔ μ.mass {x | p x} = 1 := Iff.rfl

instance : μ.ae.NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, μ.mem_ae, μ.mass_empty]
  exact zero_ne_one

lemma le_const_ae (hf : HasBound f) {c : ℝ} (h : ∀ᶠ x in μ.ae, f x ≤ c) : μ f ≤ c := by
  obtain ⟨d, hd⟩ := hf.upper
  have h' := μ.le_mass hf (s := {x | f x ≤ c}) (c := c) (fun _ h ↦ h) (fun x _ ↦ hd x)
  rwa [(μ.ae_iff).mp h, sub_self, mul_one, mul_zero, add_zero] at h'

lemma mono_ae (hf : HasBound f) (hg : HasBound g) (h : ∀ᶠ x in μ.ae, f x ≤ g x) :
    μ f ≤ μ g := by
  rw [← sub_nonpos, ← μ.sub]
  exact μ.le_const_ae (hf.sub hg) (h.mono (fun _ ↦ sub_nonpos.mpr))

lemma congr_ae (hf : HasBound f) (hg : HasBound g) (h : f =ᶠ[μ.ae] g) : μ f = μ g :=
  (μ.mono_ae hf hg h.le).antisymm (μ.mono_ae hg hf h.symm.le)

@[simp] lemma ae_dirac (a : α) : (dirac a).ae = pure a := by
  classical
  ext s
  rw [mem_pure, mem_ae, mass_dirac, indicator_apply]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false zero_ne_one ‹_›

lemma ae_map (k : α → β) : (μ.map k).ae = μ.ae.map k := by
  ext s
  rw [mem_map, mem_ae, mem_ae, mass_map]

lemma hasBound_mass (k : α → Mean β) (s : Set β) : HasBound fun a ↦ (k a).mass s :=
  ((HasBound.const _).indicator s).mean _

lemma ae_bind {k : α → Mean β} {p : β → Prop}
    (h : ∀ᶠ x in μ.ae, ∀ᶠ y in (k x).ae, p y) : ∀ᶠ y in (μ.bind k).ae, p y := by
  rw [ae_iff, mass_bind]
  exact (μ.congr_ae (hasBound_mass _ _) (.const 1) h).trans (μ.const _)

lemma ae_mix (ν : Mean α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : α → Prop}
    (h : ∀ᶠ x in μ.ae, p x) (h' : ∀ᶠ x in ν.ae, p x) : ∀ᶠ x in (μ.mix ν ht).ae, p x := by
  rw [ae_iff, mass_mix, μ.ae_iff.mp h, ν.ae_iff.mp h', mul_one, mul_one, sub_add_cancel]

lemma ae_finset (s : Finset α) (p : α → ℝ) (hp hs) :
    ∀ᶠ a in (finset s p hp hs).ae, a ∈ s := by
  rw [ae_iff, mass, finset_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) hs
  intro a ha
  rw [indicator_of_mem (show a ∈ {x | x ∈ s} from ha), mul_one]

end OAI.NumberTheory.Langlands.Mean
