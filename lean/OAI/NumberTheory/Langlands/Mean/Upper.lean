module

public import OAI.NumberTheory.Langlands.MeanBasic
public import Mathlib.Data.EReal.Inv

/-!
# Upper extension of a mean

Monotone extension to extended reals via truncation from below. Useful for
price inequalities: no measurability, and additive on the functions bounded above.
Outside this domain, the value is just +∞.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

variable {α : Type*} (μ : Mean α) {f g : α → EReal}
variable {u : α → ℝ} {a : EReal}

/-- For `f` bounded above. Takes `⊤` otherwise. -/
def upper (f : α → EReal) : EReal :=
  ⨅ u : α → ℝ, ⨅ _ : HasBound u, ⨅ _ : ∀ x, f x ≤ u x, (μ u : EReal)

lemma upper_le (hu : HasBound u) (h : ∀ x, f x ≤ u x) : μ.upper f ≤ μ u :=
  iInf_le_of_le u (iInf_le_of_le hu (iInf_le _ h))

lemma le_upper
    (h : ∀ u : α → ℝ, HasBound u → (∀ x, f x ≤ u x) → a ≤ μ u) :
    a ≤ μ.upper f :=
  le_iInf fun u => le_iInf fun hu => le_iInf (h u hu)

lemma upper_lt_iff : μ.upper f < a ↔
    ∃ u : α → ℝ, HasBound u ∧ (∀ x, f x ≤ u x) ∧ (μ u : EReal) < a := by
  simp only [upper, iInf_lt_iff, exists_prop]

@[gcongr]
lemma upper_mono (h : ∀ x, f x ≤ g x) : μ.upper f ≤ μ.upper g :=
  μ.le_upper fun _ hu he => μ.upper_le hu fun x => (h x).trans (he x)

lemma upper_coe (hu : HasBound u) : μ.upper (fun x => ↑(u x)) = μ u :=
  (μ.upper_le hu fun _ => le_rfl).antisymm (μ.le_upper fun _ hv he =>
    EReal.coe_le_coe_iff.mpr (μ.mono hu hv fun x => EReal.coe_le_coe_iff.mp (he x)))

lemma upper_ne_top_iff : μ.upper f ≠ ⊤ ↔ ∃ b : ℝ, ∀ x, f x ≤ b := by
  rw [← lt_top_iff_ne_top, μ.upper_lt_iff]
  constructor
  · rintro ⟨u,hu,h,_⟩
    obtain ⟨b,hb⟩ := hu.upper
    exact ⟨b, fun x => (h x).trans (EReal.coe_le_coe_iff.mpr (hb x))⟩
  · rintro ⟨b,hb⟩
    exact ⟨fun _ => b, .const _, hb, EReal.coe_lt_top _⟩

lemma upper_ne_top {b : ℝ} (h : ∀ x, f x ≤ b) : μ.upper f ≠ ⊤ :=
  μ.upper_ne_top_iff.mpr ⟨_,h⟩

section Trunc

variable {b : ℝ} (h : ∀ x, f x ≤ b)
include h

lemma bound_trunc (a : ℝ) (x : α) :
    max (f x) ↑a ≤ ↑(max b a) := by
  exact max_le ((h x).trans (EReal.coe_le_coe_iff.mpr (le_max_left ..)))
    (EReal.coe_le_coe_iff.mpr (le_max_right ..))

lemma coe_trunc (a : ℝ) (x : α) : ↑(max (f x) ↑a).toReal = max (f x) ↑a :=
  EReal.coe_toReal ((bound_trunc h a x).trans_lt (EReal.coe_lt_top _)).ne
    (((EReal.bot_lt_coe a).trans_le (le_max_right ..)).ne')

lemma hasBound_trunc (a : ℝ) :
    HasBound (fun x => (max (f x) ↑a).toReal) := by
  apply HasBound.of_le (a := a) (b := max b a)
  · intro x
    rw [← EReal.coe_le_coe_iff, coe_trunc h]; exact le_max_right ..
  · intro x
    rw [← EReal.coe_le_coe_iff, coe_trunc h]
    exact bound_trunc h a x

lemma upper_trunc :
    μ.upper f = ⨅ a : ℝ, (μ (fun x => (max (f x) ↑a).toReal) : EReal) := by
  apply le_antisymm
  · exact le_iInf fun a => μ.upper_le (hasBound_trunc h a) fun x =>
      (le_max_left ..).trans_eq (coe_trunc h a x).symm
  · apply μ.le_upper
    intro u hu he
    obtain ⟨a,ha⟩ := hu.lower
    exact iInf_le_of_le a <| EReal.coe_le_coe_iff.mpr <| μ.mono (hasBound_trunc h a) hu fun x =>
      EReal.coe_le_coe_iff.mp ((coe_trunc h a x).trans_le (max_le (he x)
        (EReal.coe_le_coe_iff.mpr (ha x))))

end Trunc

@[simp] lemma upper_const (r : EReal) : μ.upper (fun _ => r) = r := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real ha
    simpa using (μ.upper_le (HasBound.const b) fun _ => hb.le).trans
      (by simpa using hb'.le : (μ (fun _ => b) : EReal) ≤ a)
  · apply μ.le_upper
    intro u hu he
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real ha
    exact hb.le.trans (EReal.coe_le_coe_iff.mpr (μ.const_le hu fun x =>
      EReal.coe_le_coe_iff.mp (hb'.le.trans (he x))))

lemma upper_add (hf : μ.upper f ≠ ⊤) (hg : μ.upper g ≠ ⊤) :
    μ.upper (fun x => f x + g x) = μ.upper f + μ.upper g := by
  apply le_antisymm
  · refine EReal.le_add_of_forall_gt (.inr hg) (.inl hf) fun a ha b hb => ?_
    obtain ⟨u,hu,hu',hu''⟩ := μ.upper_lt_iff.mp ha
    obtain ⟨v,hv,hv',hv''⟩ := μ.upper_lt_iff.mp hb
    refine le_trans (μ.upper_le (hu.add hv) (fun x => ?_)) ?_
    · rw [EReal.coe_add]; exact add_le_add (hu' x) (hv' x)
    · rw [μ.add, EReal.coe_add]; exact add_le_add hu''.le hv''.le
  · apply μ.le_upper
    intro u hu h
    obtain ⟨c,hc⟩ := hu.lower
    obtain ⟨a,ha⟩ := μ.upper_ne_top_iff.mp hf
    obtain ⟨b,hb⟩ := μ.upper_ne_top_iff.mp hg
    let v := fun x => (max (f x) ↑(c-b)).toReal
    have hv := hasBound_trunc ha (c-b)
    have hv' (x) : f x ≤ ↑(v x) :=
      (le_max_left ..).trans_eq (coe_trunc ha (c-b) x).symm
    have hw' (x) : g x ≤ ↑(u x - v x) := by
      rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp),
        show (v x : EReal) = _ from coe_trunc ha (c-b) x, add_comm]
      rcases le_total (f x) ↑(c-b) with he|he
      · rw [max_eq_right he]
        refine (add_le_add_right (hb x) _).trans ?_
        rw [← EReal.coe_add, sub_add_cancel]
        exact EReal.coe_le_coe_iff.mpr (hc x)
      · rw [max_eq_left he]; exact h x
    refine (add_le_add (μ.upper_le hv hv') (μ.upper_le (hu.sub hv) hw')).trans ?_
    rw [← EReal.coe_add, μ.sub, add_sub_cancel]

lemma upper_add_const (f : α → EReal) (c : ℝ) :
    μ.upper (fun x => f x + ↑c) = μ.upper f + c := by
  by_cases hf : μ.upper f = ⊤
  · rw [hf, EReal.top_add_coe]
    by_contra hn
    obtain ⟨b,hb⟩ := μ.upper_ne_top_iff.mp hn
    apply μ.upper_ne_top (b := b-c) _ hf
    intro x
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact hb x
  · rw [μ.upper_add hf (by simp), μ.upper_const]

private lemma upper_mul_const_le (f : α → EReal) {c : ℝ} (hc : 0 < c) :
    μ.upper (fun x => f x * ↑c) ≤ μ.upper f * ↑c := by
  have hc' : (0:EReal) < c := EReal.coe_pos.mpr hc
  rw [mul_comm (μ.upper f), ← EReal.div_le_iff_le_mul hc' (by simp)]
  apply μ.le_upper; intro u hu he
  rw [EReal.div_le_iff_le_mul hc' (by simp), mul_comm, ← EReal.coe_mul, ← μ.mul_const]
  apply μ.upper_le (hu.mul_const c)
  intro x
  rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_right (he x) hc'.le

lemma upper_mul_const (f : α → EReal) {c : ℝ} (hc : 0 ≤ c) :
    μ.upper (fun x => f x * ↑c) = μ.upper f * ↑c := by
  rcases hc.eq_or_lt with h|h
  · subst c; simp
  refine le_antisymm (μ.upper_mul_const_le f h) ?_
  have hz := μ.upper_mul_const_le (fun x => f x * ↑c) (inv_pos.mpr h)
  simp only [mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ h.ne', EReal.coe_one, mul_one] at hz
  refine (mul_le_mul_of_nonneg_right hz (EReal.coe_nonneg.mpr h.le)).trans ?_
  rw [mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ h.ne', EReal.coe_one, mul_one]

lemma upper_const_mul {c : ℝ} (hc : 0 ≤ c) (f : α → EReal) :
    μ.upper (fun x => ↑c * f x) = ↑c * μ.upper f := by
  simp only [mul_comm (↑c : EReal), μ.upper_mul_const f hc]

lemma upper_sum {ι : Type*} (s : Finset ι) (F : ι → α → EReal)
    (h : ∀ i ∈ s, μ.upper (F i) ≠ ⊤) :
    μ.upper (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, μ.upper (F i) := by
  classical
  suffices μ.upper (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, μ.upper (F i) ∧
    μ.upper (fun x => ∑ i ∈ s, F i x) ≠ ⊤ from this.left
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨he,hf⟩ := ih h.2
    simp only [Finset.sum_insert hi, μ.upper_add h.1 hf]
    exact ⟨by rw [he], EReal.add_ne_top h.1 hf⟩

end OAI.NumberTheory.Langlands.Mean
