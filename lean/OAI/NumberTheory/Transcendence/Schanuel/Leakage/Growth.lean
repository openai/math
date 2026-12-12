module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

/-!
# Exponential growth bounds

Upper bounds on log norm in the temperature scale, for cloud-dependent
coefficient spaces (modes × registers). In contrast to uniform bounds these
are sharp as exponents but allow unspecified subexponential factors.
Compare Presentation.MatrixIso.Tight (exponent ≤ 0), MovingFlags.LogScale (germs, fixed
target) and the seed's Arith.Scale (dyadic sequences).
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
variable {E F G : ι → Type*}

def Bound (w : ThermalScale ι) [∀ i, Norm (E i)] (f : ∀ i, E i) (r : ℝ) : Prop :=
  ∀ δ : ℝ, r < δ → ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (δ / w.temp i)

def Moderate (w : ThermalScale ι) [∀ i, Norm (E i)] (f : ∀ i, E i) : Prop :=
  ∃ r : ℝ, Bound w f r

def scale (w : ThermalScale ι) (r : ℝ) [∀ i, SMul ℂ (E i)] (f : ∀ i, E i) (i : ι) : E i :=
  (Real.exp (r / w.temp i) : ℂ) • f i

variable {r s t : ℝ} {f : ∀ i, E i}

lemma tendsto_temp_zero (w : ThermalScale ι) : Tendsto w.temp w.U (𝓝 0) :=
  squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim

lemma tendsto_exp_div_temp (w : ThermalScale ι) (hr : 0 < r) :
    Tendsto (fun i => Real.exp (r / w.temp i)) w.U atTop := by
  have h : Tendsto w.temp w.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_temp_zero w, .of_forall w.temp_pos⟩
  simp only [div_eq_mul_inv]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp h |>.const_mul_atTop hr)

section
variable [∀ i, Norm (E i)]

lemma Bound.of_norm_le [∀ i, Norm (F i)] (hf : Bound w f r) {g : ∀ i, F i}
    (h : ∀ᶠ i in w.U, ‖g i‖ ≤ ‖f i‖) : Bound w g r := by
  intro δ hδ
  filter_upwards [hf δ hδ, h] with i a b using b.trans a

lemma Bound.congr (hf : Bound w f r) {g : ∀ i, E i}
    (h : ∀ᶠ i in w.U, f i = g i) : Bound w g r :=
  hf.of_norm_le (h.mono fun _ e => (congrArg _ e).ge)

lemma Bound.mono (hf : Bound w f r) (h : r ≤ s) : Bound w f s :=
  fun δ hδ => hf δ (h.trans_lt hδ)

lemma Bound.moderate (hf : Bound w f r) : Moderate w f := ⟨_, hf⟩

lemma Moderate.of_norm_le [∀ i, Norm (F i)] (hf : Moderate w f) {g : ∀ i, F i}
    (h : ∀ᶠ i in w.U, ‖g i‖ ≤ ‖f i‖) : Moderate w g :=
  (hf.choose_spec.of_norm_le h).moderate

lemma Moderate.congr (hf : Moderate w f) {g : ∀ i, E i}
    (h : ∀ᶠ i in w.U, f i = g i) : Moderate w g :=
  (hf.choose_spec.congr h).moderate

lemma bound_exp_of_tendsto {t : ι → ℝ} (ht : Tendsto t w.U (𝓝 r))
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (t i / w.temp i)) : Bound w f r := by
  intro δ hδ
  filter_upwards [h, ht.eventually (ge_mem_nhds hδ)] with i hi hi'
  exact hi.trans (Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr hi'))

lemma bound_exp (h : ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (r / w.temp i)) : Bound w f r :=
  bound_exp_of_tendsto tendsto_const_nhds h

lemma bound_of_const (r : ℝ) (h : ∀ᶠ i in w.U, ‖f i‖ ≤ r) : Bound w f 0 := by
  intro δ hδ
  filter_upwards [h, (tendsto_exp_div_temp w hδ).eventually (eventually_ge_atTop r)]
    with i a b using a.trans b

lemma bound_const (w : ThermalScale ι) {A : Type*} [Norm A] (c : A) :
    Bound w (fun _ ↦ c) 0 :=
  bound_of_const _ (.of_forall fun _ => le_rfl)

end

lemma Bound.of_norm_le_mul [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, Norm (F i)] [∀ i, Norm (G i)]
    {g : ∀ i, F i} {k : ∀ i, G i} (hf : Bound w f r) (hg : Bound w g s)
    (h : ∀ᶠ i in w.U, ‖k i‖ ≤ ‖f i‖ * ‖g i‖) :
    Bound w k (r + s) := by
  intro δ hδ
  obtain ⟨a, ar, ha⟩ := exists_between (show r < δ - s by linarith)
  filter_upwards [h, hf a ar, hg (δ - a) (by linarith)] with i hk hf hg
  calc
    _ ≤ _ := hk
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, add_sub_cancel]

section
variable [∀ i, SeminormedAddCommGroup (E i)] {g : ∀ i, E i}

lemma bound_zero (w : ThermalScale ι) : Bound w (fun i => (0 : E i)) r :=
  bound_exp (.of_forall fun _ => by simp [Real.exp_nonneg])

lemma moderate_zero (w : ThermalScale ι) : Moderate w (fun i => (0 : E i)) :=
  (bound_zero w (r := 0)).moderate

lemma Bound.neg (hf : Bound w f r) : Bound w (fun i => -f i) r :=
  hf.of_norm_le (.of_forall fun _ => (norm_neg _).le)

lemma Moderate.neg (hf : Moderate w f) : Moderate w (fun i => -f i) :=
  hf.choose_spec.neg.moderate

lemma Bound.add (hf : Bound w f r) (hg : Bound w g r) :
    Bound w (fun i => f i + g i) r := by
  intro δ hδ
  obtain ⟨a, ar, ha⟩ := exists_between hδ
  filter_upwards [hf a ar, hg a ar,
    (tendsto_exp_div_temp w (sub_pos.mpr ha)).eventually (eventually_ge_atTop 2)]
    with i hf hg h
  refine (norm_add_le _ _).trans ((add_le_add hf hg).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, sub_add_cancel]

lemma Bound.sub (hf : Bound w f r) (hg : Bound w g r) :
    Bound w (fun i => f i - g i) r := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Moderate.add (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i + g i) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ((ha.mono (le_max_left a b)).add (hb.mono (le_max_right _ _))).moderate

lemma Moderate.sub (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i - g i) := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma bound_sum {J : Type*} (S : Finset J) (g : J → ∀ i, E i)
    (h : ∀ j ∈ S, Bound w (g j) r) : Bound w (fun i => ∑ j ∈ S, g j i) r := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact bound_zero w
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end

section
variable [∀ i, NonUnitalSeminormedRing (E i)] {g : ∀ i, E i}

lemma Bound.mul (hf : Bound w f r) (hg : Bound w g s) :
    Bound w (fun i => f i * g i) (r + s) :=
  hf.of_norm_le_mul hg (.of_forall fun _ => norm_mul_le _ _)

lemma Moderate.mul (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i * g i) :=
  (hf.choose_spec.mul hg.choose_spec).moderate

end
section
variable {K : Type*} [NormedField K] [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace K (E i)] {c : ι → K}

lemma Bound.smul (hc : Bound w c r) (hf : Bound w f s) :
    Bound w (fun i => c i • f i) (r + s) :=
  hc.of_norm_le_mul hf (.of_forall fun _ => norm_smul_le _ _)

lemma Moderate.smul (hc : Moderate w c) (hf : Moderate w f) :
    Moderate w (fun i => c i • f i) :=
  (hc.choose_spec.smul hf.choose_spec).moderate

end

section

lemma bound_rate (w : ThermalScale ι) (r : ℝ) :
    Bound w (fun i => (Real.exp (r / w.temp i) : ℂ)) r :=
  bound_exp (.of_forall fun _ => by simp [-Complex.ofReal_exp])

variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

lemma Bound.scale (hf : Bound w f s) (r : ℝ) : Bound w (scale w r f) (r + s) :=
  (bound_rate w r).smul hf

lemma Moderate.scale (hf : Moderate w f) (r : ℝ) : Moderate w (scale w r f) :=
  (hf.choose_spec.scale r).moderate

variable (w f r s)

@[simp] lemma scale_zero : scale w 0 f = f := by ext; simp [scale]

lemma scale_scale : scale w r (scale w s f) = scale w (r+s) f := by
  ext; rw [scale, scale, scale, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div]
end

section
variable {M N P Q : ι → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (N i)]
    {a : ∀ i, Matrix (M i) (N i) ℂ}

lemma bound_one (w : ThermalScale ι) :
    Bound w (fun i => (1 : Matrix (N i) (N i) ℂ)) 0 :=
  bound_of_const 1 (.of_forall fun _ => l2_opNorm_one_le)

lemma moderate_one (w : ThermalScale ι) :
    Moderate w (fun i => (1 : Matrix (N i) (N i) ℂ)) :=
  (bound_one w).moderate

lemma Bound.mmul [∀ i, DecidableEq (P i)] {b : ∀ i, Matrix (N i) (P i) ℂ}
    (ha : Bound w a r) (hb : Bound w b s) :
    Bound w (fun i => a i * b i) (r + s) :=
  ha.of_norm_le_mul hb (.of_forall fun _ => l2_opNorm_mul _ _)

lemma Moderate.mmul [∀ i, DecidableEq (P i)] {b : ∀ i, Matrix (N i) (P i) ℂ}
    (ha : Moderate w a) (hb : Moderate w b) :
    Moderate w (fun i => a i * b i) :=
  (ha.choose_spec.mmul hb.choose_spec).moderate

lemma Bound.kronecker [∀ i, DecidableEq (Q i)] {b : ∀ i, Matrix (P i) (Q i) ℂ}
    (ha : Bound w a r) (hb : Bound w b s) :
    Bound w (fun i => a i ⊗ₖ b i) (r + s) :=
  ha.of_norm_le_mul hb (.of_forall fun _ => l2_opNorm_kronecker_le _ _)

lemma Moderate.kronecker [∀ i, DecidableEq (Q i)] {b : ∀ i, Matrix (P i) (Q i) ℂ}
    (ha : Moderate w a) (hb : Moderate w b) :
    Moderate w (fun i => a i ⊗ₖ b i) :=
  (ha.choose_spec.kronecker hb.choose_spec).moderate

lemma bound_pmat (w : ThermalScale ι) (e : ∀ i, N i ≃ M i) [∀ i, DecidableEq (M i)] :
    Bound w (fun i => (e i).pmat ℂ) 0 :=
  bound_of_const 1 (.of_forall fun _ => Equiv.norm_pmat_le _)

end

lemma bound_zero_iff_tight {X Y : Frame ι} (m : Mats Y X) :
    Bound w m 0 ↔ MatrixIso.Tight w.U w.temp m := Iff.rfl

section
variable [∀ i, Norm (E i)] {S : ι → Type*} {f : ∀ i, S i → E i}

/-- Uniform eventual bound from testing all sequences of arguments. -/
lemma bound_uniform [∀ i, Nonempty (S i)]
    (h : ∀ z : ∀ i, S i, Bound w (fun i => f i (z i)) r) {δ : ℝ} (hδ : r < δ) :
    ∀ᶠ i in w.U, ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i) := by
  have : ∀ i, ∃ z : S i, ‖f i z‖ ≤ Real.exp (δ / w.temp i) →
      ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i) := by
    intro i
    by_cases h' : ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i)
    · exact ⟨Classical.ofNonempty, fun _ => h'⟩
    push Not at h'
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, fun e => (hz.not_ge e).elim⟩
  choose z hz using this
  filter_upwards [h z δ hδ] with i hi using hz i hi

end

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
