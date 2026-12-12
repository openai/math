module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Singular

/-!
# Laws for slots

Here we develop conditions to be imposed on slot distributions on
`𝓞 F`:

* `Thick`: a density property, including an atom bound.
* `Near`: support near 1 in scaled space (more precisely, bounded
  deviations at scale δ).
* roughness.
* `Regular`: conditions on the major-arc kernel, which is a hybrid
  Fourier transform. We want the arithmetic and archimedean factors
  to separate, with the former given by a Ramanujan sum. We also
  want decay and some limiting positivity of the archimedean factor.

Besides technical preliminaries we show robustness to a little
pruning and, importantly, that taking independent products of
entries preserves the properties (adjusting scales).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

/-! ## Approximation calculus -/
section

variable {A E G : Type*} {C : Cut} {r s : Fam ℝ}

section
variable [SeminormedAddCommGroup E] {u v w : Fam E}

/-- Close in norm with saving. -/
def Close (C : Cut) (r : Fam ℝ) (a b : Fam E) : Prop :=
  ‖a - b‖ ≪≪[C] r

namespace Close

theorem saving (h : Close C r u v) : ‖u - v‖ ≪≪[C] r := h

theorem symm (h : Close C r u v) : Close C r v u :=
  h.saving.congr_left (always (norm_sub_rev ..))

theorem trans (h : Close C r u v) (h' : Close C r v w) : Close C r u w :=
  (h.saving.norm_add h'.saving).congr_left (always (by intro; simp))

theorem of_eq (e : Ev (u = v)) (hr : Ev (r ≠ 0)) : Close C r u v :=
  saving_zero (e.mono fun _ hi => by simp [hi]) hr

theorem same (e : Ev (u = v)) : Close C 1 u v := of_eq e (always one_ne_zero)

theorem refl (u : Fam E) : Close C 1 u u := same (always rfl)

theorem congr_left (h : Close C r u v) (e : Ev (u = w)) : Close C r w v :=
  (of_eq e h.saving.ne).symm.trans h

theorem congr_right (h : Close C r u v) (e : Ev (v = w)) : Close C r u w :=
  h.trans (of_eq e h.saving.ne)

theorem relax (h : Close C r u v) (hr : r ≪[C] s) : Close C s u v :=
  h.saving.trans_price hr

theorem ground (h : Close C r u v) : Close base r u v := h.saving.base

theorem limit (h : Close C 1 u v) {b : E} (hv : ToLimit v b) : ToLimit u b := by
  simpa using h.saving.tendsto_of_norm.add hv

theorem of_limits {a : E} (hu : ToLimit u a) (hv : ToLimit v a) : Close base 1 u v :=
  saving_norm_one_iff.mpr (by simpa using hu.sub hv)

theorem price (h : Close C r u v) (hv : ‖v‖ ≪[C] r) : ‖u‖ ≪[C] r := by
  simpa using h.saving.price.norm_add hv

theorem norm (h : Close C r u v) : Close C r ‖u‖ ‖v‖ :=
  Price.trans_saving (.of_norm_le (always (abs_norm_sub_norm_le ..))) h.saving

theorem detail {x y : Fam ℝ} (h : Close C r x y) : x - y ≪≪[C] r :=
  saving_abs_left.mp h

theorem real {x y : Fam ℝ} (h : x - y ≪≪[C] r) : Close C r x y :=
  saving_abs_left.mpr h

theorem comparable {x y : Fam ℝ} (h : Close C r x y) (hy : r ≪[C] y) :
    x ≍[base] y := by
  simpa using (h.detail.trans_price hy).base.add_comparable

theorem bound (h : Close C r u v) (hr : r ≪[C] s) (hv : ‖v‖ ≪[base] s) :
    ‖u‖ ≪[base] s :=
  (h.relax hr).ground.price hv

theorem add {x y : Fam E} (h : Close C r u v) (h' : Close C r x y) :
    Close C r (u + x) (v + y) :=
  (h.saving.norm_add h'.saving).congr_left (always (by intro; rw [add_sub_add_comm]))

theorem sum {t : Finset A} {f g : Fam (A → E)} (h : ∀ a ∈ t, Close C r (f a) (g a))
    (hr : Ev (r ≠ 0)) :
    Close C r (∑ a ∈ t, f a) (∑ a ∈ t, g a) := by
  simp only [Close, ← sum_sub_distrib]
  exact Saving.norm_sum (.sum h hr)

theorem avg [NormedSpace ℝ E] {μ : Fam (Law A)} {f g : Fam (A → E)}
    (h : ∀ a : Fam A, Ev (a ∈ μ.supp) → Close C r (f a) (g a)) :
    Close C r (μ.avg f) (μ.avg g) := by
  simp only [Close, ← Law.avg_sub]
  exact saving_norm_avg h

theorem ofReal {x y : Fam ℝ} (h : Close C r x y) : Close C r (Complex.ofReal x) (Complex.ofReal y) := by
  simpa only [Close,← Complex.ofReal_sub, Complex.norm_real] using h

theorem uncast {x y : Fam ℝ} (h : Close C r (Complex.ofReal x) (Complex.ofReal y)) : Close C r x y := by
  simpa only [Close,← Complex.ofReal_sub, Complex.norm_real] using h

theorem phase {x y : Fam ℝ} (h : Close C r x y) : Close C r (phase x) (phase y) :=
  (price_phase x y).of_base.trans_saving h.detail

end Close
end

section
variable [NormedCommRing E] {u v w : Fam E}

theorem price_mul (hu : ‖u‖ ≪[C] r) (hv : ‖v‖ ≪[C] s) :
    ‖u*v‖ ≪[C] r*s :=
  Price.trans (.of_norm_le (always (norm_mul_le ..))) (hu.mul hv)

theorem price_mul_bound (hu : ‖u‖ ≪[C] 1) (hv : ‖v‖ ≪[C] 1) :
    ‖u*v‖ ≪[C] 1 := by simpa using price_mul hu hv

theorem price_prod_bound {t : Finset A} {f : Fam (A → E)}
    (h : ∀ a ∈ t, ‖f a‖ ≪[C] 1) :
    ‖∏ a ∈ t, f a‖ ≪[C] 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | insert _ _ ha ih =>
    simp only [prod_insert ha]
    exact price_mul_bound (h _ (mem_insert_self ..)) (ih fun _ hb => h _ (mem_insert_of_mem hb))

namespace Close

theorem mul_by (h : Close C r u v) (hw : ‖w‖ ≪[C] 1) :
    Close C r (u*w) (v*w) := by
  simp only [Close,← sub_mul]
  exact Price.trans_saving (.of_norm_le (always (norm_mul_le ..))) (h.saving.mul_price_bound hw)

theorem by_mul (h : Close C r u v) (hw : ‖w‖ ≪[C] 1) :
    Close C r (w*u) (w*v) := by simpa only [mul_comm] using h.mul_by hw

theorem mul {x y : Fam E} (h : Close C r u v) (h' : Close C r x y)
    (hu : ‖u‖ ≪[C] 1) (hy : ‖y‖ ≪[C] 1) :
    Close C r (u*x) (v*y) :=
  (h'.by_mul hu).trans (h.mul_by hy)

theorem prod {t : Finset A} {f g : Fam (A → E)} (h : ∀ a ∈ t, Close C r (f a) (g a))
    (hf : ∀ a ∈ t, ‖f a‖ ≪[C] 1) (hg : ∀ a ∈ t, ‖g a‖ ≪[C] 1) (hr : Ev (r ≠ 0)) :
    Close C r (∏ a ∈ t, f a) (∏ a ∈ t, g a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact of_eq (always rfl) hr
  | insert _ _ ha ih =>
    simp only [forall_mem_insert] at h hf hg
    simp only [prod_insert ha]
    exact h.1.mul (ih h.2 hf.2 hg.2) hf.1 (price_prod_bound hg.2)

theorem prod_one {t : Finset A} {f g : Fam (A → E)}
    (h : ∀ a ∈ t, Close C 1 (f a) (g a))
    (hf : ∀ a ∈ t, ‖f a‖ ≪[C] 1) :
    Close C 1 (∏ a ∈ t, f a) (∏ a ∈ t, g a) :=
  prod h hf (fun a ha => (h a ha).symm.price (hf a ha)) (always one_ne_zero)

end Close
end

/-- Cancellation with an appreciable factor. -/
theorem Close.cancel {u v w : Fam ℂ} (h : Close C 1 (w*u) (w*v))
    (hw : 1 ≪[C] ‖w‖) : Close C 1 u v := by
  simp only [Close,← mul_sub,norm_mul] at h ⊢
  price [h,hw]

end

/-! ## Losing negligible mass -/

section

variable {A E : Type*}

/-- ν may be obtained from μ by deleting some weight. -/
structure Kept (c : ℝ) (ν μ : Law A) : Prop where
  pos : 0 < c
  le_one : c ≤ 1
  le : ∀ a, c * ν.weight a ≤ μ.weight a

namespace Kept
variable {c : ℝ} {ν μ : Law A}

theorem given (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p) :
    Kept (μ.prob p) (μ.given p hp) μ := by
  classical
  refine ⟨hp,μ.prob_le_one _,fun a => ?_⟩
  rw [Law.weight_given,mul_div_cancel₀ _ hp.ne']
  split
  · rfl
  · exact μ.nonneg _

theorem sub (h : Kept c ν μ) : ν.supp ⊆ μ.supp :=
  fun _ ha => Law.mem_supp_pos.mpr ((mul_pos h.pos (Law.mem_supp_pos.mp ha)).trans_le (h.le _))

theorem prob (h : Kept c ν μ) (p : A → Prop) : c * ν.prob p ≤ μ.prob p := by
  classical
  rw [Law.prob_eq,Law.prob_eq,ν.avg_eq_sum _ h.sub,mul_sum,Law.avg]
  exact sum_le_sum fun a _ => by by_cases p a <;> simp [*, h.le]

theorem map (h : Kept c ν μ) (f : A → E) : Kept c (ν.map f) (μ.map f) :=
  ⟨h.pos,h.le_one, fun _ => by rw [Law.weight_map,Law.weight_map]; exact h.prob _⟩

theorem iid (h : Kept c ν μ) (n : ℕ) : Kept (c^n) (ν.iid n) (μ.iid n) := by
  refine ⟨pow_pos h.pos _,pow_le_one₀ h.pos.le h.le_one,fun a => ?_⟩
  rw [Law.weight_iid,Law.weight_iid]
  simpa [prod_mul_distrib] using Finset.prod_le_prod₀
    (fun i (_ : i ∈ univ) => mul_nonneg h.pos.le (ν.nonneg (a i))) (fun _ _ => h.le _)

theorem difference (h : Kept c ν μ) :
    ∑ a ∈ μ.supp, |ν.weight a - μ.weight a| ≤ 2 * (1-c) := by
  have e : ∑ a ∈ μ.supp, ν.weight a = 1 :=
    (sum_subset h.sub fun _ _ ha => by simpa [Law.mem_supp] using ha).symm.trans ν.total
  calc
    _ ≤ ∑ a ∈ μ.supp, (μ.weight a + (1-2*c) * ν.weight a) :=
      sum_le_sum fun a _ => abs_sub_le_iff.mpr (by
        constructor
        · linarith [h.le a]
        · linarith [mul_le_mul_of_nonneg_right h.le_one (ν.nonneg a)])
    _ = _ := by rw [sum_add_distrib, ← mul_sum,e,μ.total]; ring

end Kept

/-- Can delete with negligible loss. -/
def Refines (ν μ : Fam (Law A)) : Prop :=
  ∃ c : Fam ℝ, Close modest 1 c 1 ∧ Ev (Kept c ν μ)

namespace Refines

variable {ν μ : Fam (Law A)}

theorem map (h : Refines ν μ) (f : Fam (A → E)) :
    Refines (ν.map f) (μ.map f) :=
  let ⟨_,hc,h⟩ := h
  ⟨_,hc,h.mono fun _ hi => hi.map _⟩

theorem iid (h : Refines ν μ) (n : ℕ) : Refines (ν.iid n) (μ.iid n) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c^n,?_,h.mono fun _ hi => hi.iid _⟩
  simpa using Close.prod_one (t := range n) (fun _ _ => hc) (fun _ _ => hc.price (.const _))

theorem sub (h : Refines ν μ) : Ev (ν.supp ⊆ μ.supp) :=
  let ⟨_,_,h⟩ := h
  h.mono fun _ => Kept.sub

theorem mem (h : Refines ν μ) {a : Fam A} (ha : Ev (a ∈ ν.supp)) : Ev (a ∈ μ.supp) :=
  (h.sub.and ha).mono fun _ hi => hi.1 hi.2

theorem weight (h : Refines ν μ) (a : Fam A) :
    ν.weight a ≪[base] μ.weight a := by
  obtain ⟨c,hc,h⟩ := h
  have he := Price.of_le (C:=base) (h.mono fun _ hi => mul_nonneg hi.pos.le (ν.nonneg a))
    (h.mono fun _ hi => hi.le a)
  price [he, hc.comparable (.refl _)]

theorem difference (h : Refines ν μ) :
    (∑ a ∈ μ.supp, |ν.weight a - μ.weight a|) ≪≪[modest] 1 := by
  obtain ⟨_,hc,h⟩ := h
  exact Price.trans_saving (.of_le (always (sum_nonneg fun _ _ => abs_nonneg _))
    (h.mono fun _ => Kept.difference)) (hc.symm.detail.const_mul _)

theorem avg [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Refines ν μ) {f : Fam (A → E)} (hf : Ev (∀ a, ‖f a‖ ≤ 1)) :
    Close modest 1 (ν.avg f) (μ.avg f) := by
  refine Price.trans_saving (.of_norm_le ?_) h.difference
  filter_upwards [h.sub,hf] with i hi hf
  rw [ν.avg_eq_sum _ hi,Law.avg,← sum_sub_distrib]
  exact norm_sum_le_of_le _ (fun a _ => by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf a))

/-- Can condition to exclude a negligible set. -/
theorem exclude {p : Fam (A → Prop)} (h : μ.prob p ≪≪[modest] 1) :
    ∃ ν : Fam (Law A), Refines ν μ ∧ Ev (∀ a ∈ ν.supp, ¬p a) := by
  have hc : Close modest 1 (μ.prob (fun a => ¬p a)) 1 := by
    apply Close.real; simpa [Law.prob_not] using h.neg
  have hex : Ev (∃ ν : Law A, Kept (μ.prob (fun a => ¬p a)) ν μ ∧ ∀ a ∈ ν.supp, ¬p a) := by
    filter_upwards [(hc.limit tendsto_const_nhds).eventually (lt_mem_nhds one_pos)] with i hi
    exact ⟨_,Kept.given μ _ hi,fun _ ha => ((Law.mem_supp_given ..).mp ha).2⟩
  obtain ⟨ν,hν⟩ := ev_exists.mp hex
  exact ⟨ν,⟨_,hc,(ev_and.mp hν).1⟩,(ev_and.mp hν).2⟩

end Refines
end

/-- Density property for a sequence of laws. -/
structure Thick (r : Fam ℝ) (μ : Fam (Law (𝓞 F))) : Prop where
  size : ∀ x : Fam (𝓞 F), Ev (x ∈ μ.supp) → ‖coord x‖ ≪[base] r
  atom : ∀ x : Fam (𝓞 F), μ.weight x ≪[modest] (r ^ dim F)⁻¹

variable {μ ν : Fam (Law (𝓞 F))} {r s : Fam ℝ}

theorem Thick.refines (h : Thick r μ) (h' : Refines ν μ) : Thick r ν where
  size _ hx := h.size _ (h'.mem hx)
  atom x := (h'.weight x).of_base.trans (h.atom x)

/-! ## Deviations -/
section
omit [NumberField F]

def dev [Step] (x : 𝓞 F) (r : ℝ) := δ⁻¹ • (scaled x r - 1)

theorem scaled_dev [Step] (x : 𝓞 F) (r : ℝ) :
    scaled x r = 1 + δ • dev x r := by
  rw [dev,smul_inv_smul₀ (NeZero.ne _),add_sub_cancel]

theorem dev_mul [Step] (x y : 𝓞 F) (r s : ℝ) :
    dev (x*y) (r*s) = dev y s + scaled y s * dev x r := by
  unfold dev
  rw [mul_smul_comm, ← smul_add, scaled_mul]
  congr 1
  ring

end

/-- Bounded deviation. -/
def Near (x : Fam (𝓞 F)) (r : Fam ℝ) : Prop :=
  ‖dev x r‖ ≪[base] 1

namespace Near
variable {x y : Fam (𝓞 F)}

theorem bound (h : Near x r) : ‖dev x r‖ ≪[base] 1 := h

theorem iff : Near x r ↔ ‖scaled x r - 1‖ ≪[base] δ := by
  simp only [Near,dev,norm_smul,norm_inv,Real.norm_eq_abs]
  constructor <;> intro h <;> price [h,δ_specs]

theorem limit (h : Near x r) : ToLimit (scaled x r) 1 :=
  Close.limit (C:=base) ((iff.mp h).trans_saving smallδ) tendsto_const_nhds

theorem balanced (h : Near x r) : Balanced x r :=
  ⟨1,fun _ => one_ne_zero,h.limit⟩

theorem one : Near (F:=F) 1 1 := by
  rw [iff]
  simp
  exact .zero

theorem mul (hx : Near x r) (hy : Near y s) : Near (x*y) (r*s) := by
  simp only [Near,dev_mul]
  exact hy.bound.norm_add (price_mul_bound hy.balanced.scaled_bound hx.bound)

theorem congr (hx : Near x r) (e : Ev (x = y)) : Near y r :=
  hx.bound.congr_left (e.mono fun _ hi => by rw [hi])

theorem prod {ι : Type*} {t : Finset ι} {a : Fam (ι → 𝓞 F)} {b : Fam (ι → ℝ)}
    (h : ∀ i ∈ t, Near (a i) (b i)) :
    Near (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one
  | insert _ _ hi ih =>
    simp only [prod_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end Near

/-! ## The major kernel -/

def decay (f : Vec F) := ((1 + ‖f‖) ^ smooth F)⁻¹

theorem decay_lower {f : Fam (Vec F)} (hf : ‖f‖ ≪[modest] 1) :
    1 ≪[modest] decay f := by
  have h := ((Price.refl 1).add hf).pow_bound (smooth F)
  simpa [decay] using h.inv (always (by intro; positivity))

private theorem add_one_price {u v : Fam ℝ} (h : u ≪[base] v) (hv : Ev (0 ≤ v)) :
    1 + u ≪[base] 1 + v :=
  Price.add (.of_le (always zero_le_one)
      (hv.mono fun _ => le_add_of_nonneg_right))
    (h.trans (.of_le hv (always (le_add_of_nonneg_left zero_le_one))))

theorem decay_comparable {f g : Fam (Vec F)}
    (h : ‖f‖ ≍[base] ‖g‖) :
    decay f ≍[base] decay g :=
  Comparable.inv (Comparable.pow
    ⟨add_one_price h.1 (always (norm_nonneg _)), add_one_price h.2 (always (norm_nonneg _))⟩ _)

section Kernel
variable [IsTotallyComplex F]

def archWave [Step] (r : ℝ) (f : Vec F) (x : 𝓞 F) :=
  phase (frequency f (dev x r))

@[simp] theorem norm_archWave [Step] (r : ℝ) (f : Vec F) (x) :
    ‖archWave r f x‖ = 1 := norm_phase _

@[simp] theorem archWave_zero [Step] (r : ℝ) (x : 𝓞 F) : archWave r 0 x = 1 := by
  simp [archWave]

theorem archWave_mul [Step] (r s : ℝ) (f : Vec F) (x y : 𝓞 F) :
    archWave (r*s) f (x*y) =
      archWave r (bend (scaled y s) f) x * archWave s f y := by
  rw [mul_comm (archWave ..)]
  unfold archWave
  rw [dev_mul,map_add,phase_add,frequency_bend]

def kernel [Step] (r : ℝ) (μ : Law (𝓞 F)) (ξ : Freq F) (f : Vec F) :=
  μ.avg (fun x => wave ξ x * archWave r f x)

theorem kernel_arch [Step] (r : ℝ) (μ : Law (𝓞 F)) (f) :
    kernel r μ 0 f = μ.avg (archWave r f) := by simp [kernel]

@[simp] theorem kernel_zero_zero [Step] (r : ℝ) (μ : Law (𝓞 F)) :
    kernel r μ 0 0 = 1 := by simp [kernel]

theorem kernel_norm [Step] (r : ℝ) (μ : Law (𝓞 F)) (ξ : Freq F) (f) :
    ‖kernel r μ ξ f‖ ≤ 1 :=
  μ.norm_avg_le fun _ _ => by simp

def PositiveLimit (r : Fam ℝ) (μ : Fam (Law (𝓞 F))) : Prop :=
  ∀ f : Vec F, ∃ a : ℝ, 0 ≤ a ∧ ToLimit (kernel r μ 0 f) a

structure Soft (r : Fam ℝ) (μ : Fam (Law (𝓞 F))) : Prop where
  decays : ∀ f : Fam (Vec F), (‖f‖ ≪[modest] 1) →
    ‖kernel r μ 0 f‖ ≪[base] decay f
  positive : PositiveLimit r μ

def MatchKernel (r : Fam ℝ) (μ ν : Fam (Law (𝓞 F))) : Prop :=
  ∀ (ξ : Fam (Freq F)) (f : Fam (Vec F)), Low ξ → (‖f‖ ≪[modest] 1) →
    Close modest 1 (kernel r μ ξ f) (ram ξ * kernel r ν 0 f)

structure Regular (r : Fam ℝ) (μ : Fam (Law (𝓞 F))) : Prop extends Soft r μ where
  separate : MatchKernel r μ μ

theorem MatchKernel.arch (h : MatchKernel r μ ν) {f : Fam (Vec F)}
    (hf : ‖f‖ ≪[modest] 1) :
    Close modest 1 (kernel r μ 0 f) (kernel r ν 0 f) := by
  simpa using h 0 f Low.zero hf

theorem Soft.matchKernel (hv : Soft r ν) (h : MatchKernel r μ ν) : Regular r μ where
  decays _ hf := (h.arch hf).bound (decay_lower hf) (hv.decays _ hf)
  positive f :=
    let ⟨a,ha,hl⟩ := hv.positive f
    ⟨a,ha,(h.arch (.const _)).limit hl⟩
  separate ξ f hξ hf := (h ξ f hξ hf).trans
    ((h.arch hf).symm.by_mul (.of_norm_le (always (norm_ram ξ))))

theorem Regular.refines (hv : Regular r ν) (h : Refines μ ν) : Regular r μ :=
  hv.toSoft.matchKernel fun ξ f hξ hf => Close.trans
    (h.avg (always (by intro _ _; simp))) (hv.separate ξ f hξ hf)

theorem kernel_change {f g : Fam (Vec F)} (hfg : Close base 1 f g)
    (hn : ∀ x : Fam (𝓞 F), Ev (x ∈ μ.supp) → Near x r) :
    Close base 1 (kernel r μ 0 f) (kernel r μ 0 g) := by
  simp only [kernel_arch]
  refine Close.avg fun x hx => Close.phase (Close.real ?_)
  simp only [← sub_apply, ← map_sub]
  exact (price_frequency _ _).trans_saving
    (hfg.saving.mul_price_bound (hn x hx).bound)

theorem bend_sub (a b : Arch F) (f : Vec F) :
    bend a f - bend b f = bend (a-b) f :=
  frequency.injective (ContinuousLinearMap.ext fun _ => by
    rw [map_sub,sub_apply,frequency_bend,frequency_bend,frequency_bend,
      sub_mul,map_sub])

@[simp] theorem bend_one (f : Vec F) : bend 1 f = f :=
  frequency.injective (ContinuousLinearMap.ext fun _ => by rw [frequency_bend,one_mul])

theorem close_bend {a b : Fam (Arch F)} (h : Close base 1 a b) (f : Vec F) :
    Close base 1 (bend a f) (bend b f) := by
  simp only [Close,bend_sub]
  exact (price_bend _ _).trans_saving ((Price.const _).mul_saving_bound h.saving)

theorem Balanced.bend {x : Fam (𝓞 F)} (h : Balanced x r) (f : Fam (Vec F)) :
    ‖bend (scaled x r) f‖ ≍[base] ‖f‖ := by
  refine comparable_bend_unit _ h.scaled_bound h.scaled_inv ?_ _
  filter_upwards [h.nonzero] with i hi
  apply funext
  intro w
  apply mul_inv_cancel₀
  exact smul_ne_zero (inv_ne_zero hi.2) (im_ne hi.1 w)

end Kernel

/-! ## Block laws -/

def block (μ : Law (𝓞 F)) (n : ℕ) : Law (𝓞 F) :=
  (μ.iid n).map fun a => ∏ i, a i

section
omit [NumberField F]

@[simp] theorem block_zero (μ : Law (𝓞 F)) : block μ 0 = Law.single 1 :=
  Law.ext_avg fun _ => by simp [block]

@[simp] theorem mem_block {μ : Law (𝓞 F)} {n : ℕ} {x} :
    x ∈ (block μ n).supp ↔ ∃ a : Fin n → 𝓞 F, (∀ i, a i ∈ μ.supp) ∧ ∏ i, a i = x := by
  simp [block]

theorem avg_block_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : Law (𝓞 F)) (n : ℕ) (f : 𝓞 F → E) :
    (block μ (n+1)).avg f = μ.avg (fun x => (block μ n).avg (fun y => f (x*y))) := by
  simp [block,Law.avg_iid_succ,Fin.prod_univ_succ]

theorem Refines.blocks (h : Refines ν μ) (n : ℕ) :
    Refines (block ν n) (block μ n) :=
  (h.iid n).map _

end

theorem cf_block_succ (μ : Law (𝓞 F)) (n : ℕ) (ξ : Freq F) :
    cf (block μ (n+1)) ξ = μ.avg (fun x => cf (block μ n) (pull x ξ)) := by
  simp only [cf,avg_block_succ]
  exact Law.avg_congr fun _ _ => Law.avg_congr fun _ _ => (wave_pull ..).symm

variable [IsTotallyComplex F]

theorem kernel_block_succ [Step] (r : ℝ) (μ : Law (𝓞 F)) (n : ℕ)
    (ξ : Freq F) (f : Vec F) :
    kernel (r^(n+1)) (block μ (n+1)) ξ f =
      (block μ n).avg (fun y =>
        kernel r μ (pull y ξ) (bend (scaled y (r^n)) f) * archWave (r^n) f y) := by
  rw [kernel,avg_block_succ,Law.avg_comm,pow_succ']
  refine Law.avg_congr fun y _ => ?_
  rw [kernel,← Law.avg_mul_const]
  exact Law.avg_congr fun x _ => by rw [archWave_mul,wave_pull,mul_comm y x,mul_assoc]

/-- Conditions on slot laws at scale r. -/
structure SlotLaw (r : Fam ℝ) (μ : Fam (Law (𝓞 F))) : Prop
    extends Thick r μ, Regular r μ where
  near : ∀ x : Fam (𝓞 F), Ev (x ∈ μ.supp) → Near x r
  rough : Ev (∀ x ∈ μ.supp, Rough x)

namespace SlotLaw

theorem refines (hv : SlotLaw r ν) (h : Refines μ ν) : SlotLaw r μ where
  toThick := hv.toThick.refines h
  toRegular := hv.toRegular.refines h
  near _ hx := hv.near _ (h.mem hx)
  rough := (hv.rough.and h.sub).mono fun _ hi _ hx => hi.1 _ (hi.2 hx)

/-- The limiting arch response, using choice. -/
def response (h : SlotLaw r μ) (f : Vec F) := (h.positive f).choose

theorem response_nonneg (h : SlotLaw r μ) (f : Vec F) : 0 ≤ h.response f :=
  (h.positive f).choose_spec.1

theorem response_limit (h : SlotLaw r μ) (f : Vec F) :
    ToLimit (kernel r μ 0 f) (h.response f) :=
  (h.positive f).choose_spec.2

theorem response_limit' (h : SlotLaw r μ)
    {f : Fam (Vec F)} {g : Vec F} (hfg : Close base 1 f g) :
    ToLimit (kernel r μ 0 f) (h.response g) :=
  (kernel_change hfg h.near).limit (h.response_limit g)

@[simp] theorem response_zero (h : SlotLaw r μ) : h.response 0 = 1 :=
  Complex.ofReal_injective <| tendsto_nhds_unique (h.response_limit 0) (by
    simp only [kernel_zero_zero,Complex.ofReal_one]; exact tendsto_const_nhds)

theorem block_near (h : SlotLaw r μ) (n : ℕ)
    (x : Fam (𝓞 F)) (hx : Ev (x ∈ (block μ n).supp)) : Near x (r^n) := by
  obtain ⟨a,ha⟩ := ev_exists.mp (hx.mono fun _ => mem_block.mp)
  have hb i : Near (a i) r := h.near _ (ha.mono fun _ hi => hi.1 i)
  simpa using (Near.prod (fun i _ => hb i)).congr (ev_and.mp ha).2

theorem block_rough (h : SlotLaw r μ) (n : ℕ) :
    Ev (∀ x ∈ (block μ n).supp, Rough x) := by
  filter_upwards [h.rough] with i hi x hx
  obtain ⟨a,ha,rfl⟩ := mem_block.mp hx
  exact Rough.prod fun j _ => hi _ (ha j)

theorem block_thick (h : SlotLaw ↑X μ) (n : ℕ) :
    Thick (↑X ^ n) (block μ n) where
  size _ hx := (h.block_near n _ hx).balanced.coord_bound
  atom x := by
    classical
    let s : Fam (Finset (Fin n → 𝓞 F)) := (μ.iid n).supp.filter fun a => ∏ i, a i = x
    have hs : ↑(#s) ≪[modest] 1 := by
      refine modest_tuples s x ?_ (fun a ha i => (h.near (a i)
        (ha.mono fun _ hi => Law.mem_supp_iid.mp (mem_filter.mp hi).1 i)).balanced)
      filter_upwards [h.rough] with i hi a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact ⟨he,fun j => hi _ (Law.mem_supp_iid.mp ha j)⟩
    have he : Ev ((block μ n).weight x = ∑ a ∈ s, (μ.iid n).weight a) :=
      always (by intro; rw [block,Law.weight_map,Law.prob_sum])
    refine Price.trans (.of_eq he) (Price.trans
      (.sum_card (x:=((↑X ^ n) ^ dim F)⁻¹) (fun a _ => ?_)) ?_)
    · simp only [Law.weight_iid]
      simpa only [prod_const,card_univ,Fintype.card_fin,inv_pow,pow_right_comm] using
        Price.prod (s:=univ) (fun i _ => h.atom (a i))
    · price [hs]

theorem block_positive (h : SlotLaw r μ) (n : ℕ) :
    PositiveLimit (r^n) (block μ n) := by
  induction n with
  | zero =>
    intro f
    refine ⟨1,zero_le_one,?_⟩
    simp [kernel_arch,archWave,dev]
  | succ n ih =>
    intro f
    obtain ⟨a,ha,hf⟩ := h.positive f
    obtain ⟨b,hb,hg⟩ := ih f
    refine ⟨a*b,mul_nonneg ha hb,?_⟩
    rw [Complex.ofReal_mul]
    simp only [kernel_arch] at hg
    refine Close.limit (C:=base) ?_ (hf.mul hg)
    simp only [kernel_block_succ,map_zero,
      ← Law.avg_const_mul]
    refine Close.avg fun y hy => Close.mul_by
      (kernel_change ?_ h.near) (by simp; exact .refl _)
    simpa using close_bend (Close.of_limits (h.block_near n y hy).limit tendsto_const_nhds) f

theorem block_regular (h : SlotLaw r μ) {n : ℕ} (hn : 0 < n) :
    Regular (r^n) (block μ n) := by
  obtain _|n := n
  · cases hn
  have hb := h.block_positive (n+1)
  refine ⟨⟨fun f hf => ?_,hb⟩, fun ξ f hξ hf => ?_⟩
  · simp only [kernel_block_succ,map_zero]
    refine price_norm_avg fun y hy => ?_
    simp only [norm_mul,norm_archWave,mul_one]
    have he := (h.block_near n y hy).balanced.bend f
    exact (h.decays _ (he.1.of_base.trans hf)).trans (decay_comparable he).1
  · simp only [kernel_block_succ,map_zero, ← Law.avg_const_mul,← mul_assoc]
    refine Close.avg fun y hy => ?_
    have he := (h.block_near n y hy).balanced.bend f
    have e := hξ.ram_rough ((h.block_rough n).and hy |>.mono fun _ hi => hi.1 _ hi.2)
    exact ((h.separate _ _ (hξ.pull_low y) (he.1.of_base.trans hf)).congr_right
      (e.mono fun _ hi => by rw [hi])).mul_by (by simp; exact .refl _)

/-- Products preserve the slot properties. -/
theorem blocks (h : SlotLaw ↑X μ) {n : ℕ} (hn : 0 < n) :
    SlotLaw (↑X ^ n) (block μ n) where
  toThick := h.block_thick n
  toRegular := h.block_regular hn
  near := h.block_near n
  rough := h.block_rough n

end SlotLaw
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
