module

public import OAI.Yamabe.Uhlenbeck.LpDefs

namespace OAI

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedAddCommGroup F]

variable {μ ν : Measure X} {p q r : ℝ≥0∞} {s t : Set X}
  {C D : ℝ}

namespace LpBound

variable {f : X → E}

lemma nonneg (h : LpBound μ p f C) : 0 ≤ C := by
  obtain ⟨_, _, _, hz⟩ := h
  exact lpNorm_nonneg.trans hz

lemma trans (h : LpBound μ p f C) (le : C ≤ D) : LpBound μ p f D := by
  obtain ⟨g, fg, hg, gz⟩ := h
  exact ⟨g, fg, hg, gz.trans le⟩

lemma mono_ae (h : LpBound μ p f C) {g : X → F} (le : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) :
    LpBound μ p g C := by
  obtain ⟨a, fa, ha⟩ := h
  exact ⟨a, (le.and fa).mono (fun _ l => l.1.trans l.2), ha⟩

lemma mono (h : LpBound μ p f C) {g : X → F} (le : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    LpBound μ p g C :=
  h.mono_ae (.of_forall le)

lemma mono_ae' {a : X → ℝ} (h : LpBound μ p a C) (le : ∀ᵐ x ∂μ, ‖f x‖ ≤ a x) :
    LpBound μ p f C :=
  h.mono_ae (le.mono fun _ l => l.trans (le_abs_self _))

lemma mono' {a : X → ℝ} (h : LpBound μ p a C) (le : ∀ x, ‖f x‖ ≤ a x) :
    LpBound μ p f C :=
  h.mono_ae' (.of_forall le)

lemma mono_on (h : LpBound (μ.restrict s) p f C) (sMeas : MeasurableSet s)
    {g : X → F} (le : ∀ x ∈ s, ‖g x‖ ≤ ‖f x‖) :
    LpBound (μ.restrict s) p g C :=
  h.mono_ae ((ae_restrict_mem sMeas).mono le)

lemma mono_on' {a : X → ℝ} (h : LpBound (μ.restrict s) p a C)
    (sMeas : MeasurableSet s) (le : ∀ x ∈ s, ‖f x‖ ≤ a x) :
    LpBound (μ.restrict s) p f C :=
  h.mono_ae' ((ae_restrict_mem sMeas).mono le)

lemma congr_ae (h : LpBound μ p f C) {g : X → E} (eq : f =ᵐ[μ] g) : LpBound μ p g C :=
  h.mono_ae (eq.mono fun _ e => (congrArg _ e.symm).le)

lemma congr (h : LpBound μ p f C) {g : X → E} (eq : ∀ x, f x = g x) : LpBound μ p g C :=
  h.congr_ae (.of_forall eq)

lemma congr_on (h : LpBound (μ.restrict s) p f C) (sMeas : MeasurableSet s)
    {g : X → E} (eq : ∀ x ∈ s, f x = g x) : LpBound (μ.restrict s) p g C :=
  h.congr_ae ((ae_restrict_mem sMeas).mono eq)

lemma of_memLp (hf : MemLp f p μ) (bound : lpNorm f p μ ≤ C) :
    LpBound μ p f C :=
  ⟨_, .of_forall fun _ => le_rfl, hf.norm, (lpNorm_norm hf.aestronglyMeasurable p).le.trans bound⟩

lemma self (hf : MemLp f p μ) : LpBound μ p f (lpNorm f p μ) :=
  of_memLp hf le_rfl

lemma memLp (h : LpBound μ p f C) (hf : AEStronglyMeasurable f μ) : MemLp f p μ := by
  obtain ⟨_, le, hg, _⟩ := h
  exact hg.mono hf (le.mono fun _ l => l.trans (le_abs_self _))

lemma eLpNorm_le (h : LpBound μ p f C) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal C := by
  obtain ⟨g, le, hg, bd⟩ := h
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal bd)
  rw [ofReal_lpNorm hg]
  exact eLpNorm_mono_ae hf (le.mono fun _ l => l.trans (le_abs_self _))

lemma of_eLpNorm (_hf : AEStronglyMeasurable f μ) (hC : 0 ≤ C)
    (le : eLpNorm f p μ ≤ ENNReal.ofReal C) : LpBound μ p f C := by
  have hm : MemLp f p μ := le.trans_lt ENNReal.ofReal_lt_top
  apply of_memLp hm
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans
    (ENNReal.toReal_ofReal hC).le

lemma lpNorm_le (h : LpBound μ p f C) : lpNorm f p μ ≤ C := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.eLpNorm_le hf)).trans
      (ENNReal.toReal_ofReal h.nonneg).le
  · exact (lpNorm_of_not_aestronglyMeasurable hf).le.trans h.nonneg

lemma mono_measure (h : LpBound μ p f C) (le : ν ≤ μ) : LpBound ν p f C := by
  obtain ⟨g, l, hg, b⟩ := h
  have ng := hg.mono_measure le
  refine ⟨g, ae_mono le l, ng, ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono (memLp_iff.mp hg).ne (eLpNorm_mono_measure _ le)).trans
    (toReal_eLpNorm.le.trans b)

lemma restrict (h : LpBound μ p f C) (s : Set X) : LpBound (μ.restrict s) p f C :=
  h.mono_measure Measure.restrict_le_self

lemma subset (h : LpBound (μ.restrict s) p f C) (le : t ⊆ s) :
    LpBound (μ.restrict t) p f C :=
  h.mono_measure (Measure.restrict_mono le le_rfl)

lemma norm (h : LpBound μ p f C) : LpBound μ p (fun x => ‖f x‖) C :=
  h.mono fun _ => (norm_norm _).le

lemma of_norm (h : LpBound μ p (fun x => ‖f x‖) C) : LpBound μ p f C :=
  h.mono' fun _ => le_rfl

lemma neg (h : LpBound μ p f C) : LpBound μ p (fun x => -f x) C :=
  h.mono fun _ => (norm_neg _).le

lemma zero : LpBound μ p (fun _ => (0 : E)) 0 := by
  apply of_memLp
  · exact MemLp.zero
  · simp

lemma const [IsFiniteMeasure μ] (c : E) :
    LpBound μ p (fun _ => c) (‖c‖ * μ.real Set.univ ^ p.toReal⁻¹) := by
  refine of_memLp (memLp_const _) ?_
  by_cases hp : p = 0
  · simp [hp]
  by_cases hm : μ = 0
  · subst μ
    rw [lpNorm_measure_zero]
    positivity
  rw [lpNorm_const hp hm]

lemma const_top (c : E) : LpBound μ ∞ (fun _ => c) ‖c‖ := by
  apply of_memLp
  · exact memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ => le_rfl)
  by_cases hm : μ = 0
  · simp [hm]
  rw [lpNorm_const (by simp) hm]
  simp

lemma of_top (hc : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    LpBound μ ∞ f C :=
  (const_top C).mono_ae' h |>.trans (by simp [abs_of_nonneg hc])

lemma ae (h : LpBound μ ∞ f C) : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  obtain ⟨g, le, hg, b⟩ := h
  filter_upwards [le, ae_le_lpNorm_exponent_top hg] with x l e
  exact l.trans ((le_abs_self _).trans (e.trans b))

lemma add [Fact (1 ≤ p)] {g : X → E} (h : LpBound μ p f C) (k : LpBound μ p g D) :
    LpBound μ p (fun x => f x + g x) (C + D) := by
  obtain ⟨a, la, ha, ba⟩ := h
  obtain ⟨b, lb, hb, bb⟩ := k
  refine ⟨a+b, ?_, ha.add hb, (lpNorm_add_le ha Fact.out).trans (add_le_add ba bb)⟩
  filter_upwards [la,lb] with x l₁ l₂
  exact (norm_add_le _ _).trans (add_le_add l₁ l₂)

lemma sub [Fact (1 ≤ p)] {g : X → E} (h : LpBound μ p f C) (k : LpBound μ p g D) :
    LpBound μ p (fun x => f x - g x) (C + D) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma sum [Fact (1 ≤ p)] {ι : Type*} {f : ι → X → E} {b : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, LpBound μ p (f i) (b i)) :
    LpBound μ p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_all [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {f : ι → X → E} {b : ι → ℝ}
    (h : ∀ i, LpBound μ p (f i) (b i)) :
    LpBound μ p (fun x => ∑ i, f i x) (∑ i, b i) :=
  sum fun i _ => h i

lemma prod [Fact (1 ≤ p)] {g : X → F} (h : LpBound μ p f C) (k : LpBound μ p g D) :
    LpBound μ p (fun x => (f x, g x)) (C + D) :=
  (h.norm.add k.norm).mono' fun _ => by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

lemma fst {f : X → E × F} (h : LpBound μ p f C) : LpBound μ p (fun x => (f x).1) C :=
  h.mono fun _ => le_max_left _ _

lemma snd {f : X → E × F} (h : LpBound μ p f C) : LpBound μ p (fun x => (f x).2) C :=
  h.mono fun _ => le_max_right _ _

lemma pi [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {f : X → ∀ i, E i} {b : ι → ℝ}
    (h : ∀ i, LpBound μ p (fun x => f x i) (b i)) :
    LpBound μ p f (∑ i, b i) :=
  (sum_all fun i => (h i).norm).mono' fun _ =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun _ => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

lemma apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {f : X → ∀ i, E i}
    (h : LpBound μ p f C) (i : ι) : LpBound μ p (fun x => f x i) C :=
  h.mono fun _ => norm_le_pi_norm _ _

lemma mul_norm {g : X → F} (h : LpBound μ p f C) (k : LpBound μ q g D)
    [p.HolderTriple q r] :
    LpBound μ r (fun x => ‖f x‖ * ‖g x‖) (C * D) := by
  have hc := h.nonneg
  have hd := k.nonneg
  obtain ⟨a, la, ha, ba⟩ := h
  obtain ⟨b, lb, hb, bb⟩ := k
  have hab : LpBound μ r (a • b) (C * D) := by
    apply of_eLpNorm (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) (mul_nonneg hc hd)
    refine (eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r)
      ha.aestronglyMeasurable hb.aestronglyMeasurable).trans ?_
    rw [← ofReal_lpNorm ha, ← ofReal_lpNorm hb, ENNReal.ofReal_mul hc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ba) (ENNReal.ofReal_le_ofReal bb)
  refine hab.mono_ae' ?_
  filter_upwards [la,lb] with x l₁ l₂
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul l₁ l₂ (norm_nonneg _) ((norm_nonneg _).trans l₁)

lemma mul {E : Type*} [NormedRing E] {f g : X → E}
    (h : LpBound μ p f C) (k : LpBound μ q g D) [p.HolderTriple q r] :
    LpBound μ r (fun x => f x * g x) (C * D) :=
  (h.mul_norm k).mono' fun _ => norm_mul_le _ _

lemma smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    {g : X → K} (k : LpBound μ p g C) (h : LpBound μ q f D) [p.HolderTriple q r] :
    LpBound μ r (fun x => g x • f x) (C * D) :=
  (k.mul_norm h).mono' fun _ => norm_smul_le _ _

lemma const_mul {E : Type*} [NormedRing E] {f : X → E} (h : LpBound μ p f C) (c : E) :
    LpBound μ p (fun x => c * f x) (‖c‖ * C) :=
  (const_top c).mul h

lemma const_smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    (h : LpBound μ p f C) (c : K) :
    LpBound μ p (fun x => c • f x) (‖c‖ * C) :=
  (const_top c).smul h

lemma const_mul_of_nonneg {f : X → ℝ} {c : ℝ} (h : LpBound μ p f C) (hc : 0 ≤ c) :
    LpBound μ p (fun x => c * f x) (c * C) := by
  simpa [abs_of_nonneg hc] using h.const_mul c

lemma linear [NormedSpace ℝ E] [NormedSpace ℝ F] (h : LpBound μ p f C) (A : E →L[ℝ] F) :
    LpBound μ p (fun x => A (f x)) (‖A‖ * C) :=
  (h.norm.const_mul_of_nonneg (norm_nonneg A)).mono' fun _ => A.le_opNorm _

lemma clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : X → E →L[ℝ] F}
    (k : LpBound μ p A C) (h : LpBound μ q f D) [p.HolderTriple q r] :
    LpBound μ r (fun x => A x (f x)) (C * D) :=
  (k.mul_norm h).mono' fun _ => (A _).le_opNorm _

lemma weaken [IsFiniteMeasure μ] (h : LpBound μ p f C) (le : q ≤ p) :
    LpBound μ q f (C * μ.real Set.univ ^ (q⁻¹ - p⁻¹).toReal) := by
  have : p.HolderTriple (q⁻¹-p⁻¹)⁻¹ q :=
    ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr le)]⟩
  apply of_norm
  simpa using h.mul_norm (const (p:=(q⁻¹-p⁻¹)⁻¹) (1 : ℝ))

end LpBound

/- Needed exponents for Uhlenbeck estimates. -/
scoped instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
scoped instance : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩

scoped instance : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)
scoped instance : ENNReal.HolderTriple 8 8 4 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

end Yamabe.Uhlenbeck.Estimates

end

end OAI
