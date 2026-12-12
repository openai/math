module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register
public import OAI.Analysis.RealGerm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology

/-- An ultrafilter and a small parameter. -/
structure Pace (ι : Type) where
  U : Ultrafilter ι
  eps : ι → ℝ
  eps_pos (i) : 0 < eps i
  eps_zero : Tendsto eps U (𝓝 0)

variable {ι : Type}

namespace Pace

/-- Growth slower than any positive power of the large parameter
(upper bound only). -/
def Mild (P : Pace ι) (f : ι → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : ℝ, 0 < c → ∀ᶠ i in P.U, P.eps i ^ r * f i ≤ c

variable {P : Pace ι} {f g : ι → ℝ}

lemma Mild.of_eventually_le (hf : P.Mild f)
    (h : ∀ᶠ i in P.U, g i ≤ f i) : P.Mild g := fun r hr c hc => by
  filter_upwards [hf r hr c hc, h] with i hi h
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (P.eps_pos i).le _)).trans hi

lemma Mild.of_le (hf : P.Mild f) (h : ∀ i, g i ≤ f i) : P.Mild g :=
  hf.of_eventually_le (.of_forall h)

lemma mild_of_rpow_tendsto
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun i => P.eps i ^ r * f i) P.U (𝓝 0)) : P.Mild f :=
  fun r hr _ hc => (h r hr).eventually (ge_mem_nhds hc)

lemma mild_of_tendsto {x : ℝ} (h : Tendsto f P.U (𝓝 x)) : P.Mild f := by
  apply mild_of_rpow_tendsto
  intro r hr
  simpa [Real.zero_rpow hr.ne'] using (P.eps_zero.rpow_const (p := r) (.inr hr.le)).mul h

lemma mild_const (P : Pace ι) (x : ℝ) : P.Mild (fun _ => x) :=
  mild_of_tendsto tendsto_const_nhds

lemma Mild.max (hf : P.Mild f) (hg : P.Mild g) :
    P.Mild (fun i => max (f i) (g i)) := fun r hr c hc => by
  filter_upwards [hf r hr c hc, hg r hr c hc] with i hi hi'
  rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (P.eps_pos i).le _)]
  exact max_le hi hi'

lemma Mild.rpow_tendsto (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => P.eps i ^ r * f i) P.U (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => .of_forall fun i =>
    h.trans_le (mul_nonneg (Real.rpow_nonneg (P.eps_pos i).le _) (hn i)),
    fun _ h => (hf r hr _ (half_pos h)).mono fun _ hi => hi.trans_lt (half_lt_self h)⟩

lemma Mild.tendsto (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) :
    Tendsto (fun i => P.eps i * f i) P.U (𝓝 0) := by
  simpa using hf.rpow_tendsto hn one_pos

lemma Mild.add (hf : P.Mild f) (hg : P.Mild g) :
    P.Mild (fun i => f i + g i) := fun r hr c hc => by
  filter_upwards [hf r hr _ (half_pos hc), hg r hr _ (half_pos hc)] with i hi hi'
  rw [mul_add]
  exact (add_le_add hi hi').trans (add_halves _).le

open Real in
lemma mild_neg_log_eps (P : Pace ι) : P.Mild (fun i => -Real.log (P.eps i)) := by
  have h : Tendsto P.eps P.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.eps_zero,.of_forall fun i => P.eps_pos i⟩
  apply mild_of_rpow_tendsto
  intro r hr
  simpa [Function.comp_def, mul_comm] using
    ((tendsto_log_mul_rpow_nhdsGT_zero hr).comp h).neg

lemma Mild.mul (hf : P.Mild f) (hg : P.Mild g) (hn : ∀ i, 0 ≤ g i) :
    P.Mild (fun i => f i * g i) := fun r hr c hc => by
  filter_upwards [hf _ (half_pos hr) _ hc, hg _ (half_pos hr) 1 one_pos] with i hi hi'
  rw [← add_halves r, Real.rpow_add (P.eps_pos i), mul_mul_mul_comm]
  exact (mul_le_mul hi hi'
    (mul_nonneg (Real.rpow_nonneg (P.eps_pos i).le _) (hn i)) hc.le).trans (mul_one _).le

lemma Mild.const_mul (hf : P.Mild f) {x : ℝ} (hx : 0 ≤ x) :
    P.Mild (fun i => x * f i) := by
  simpa [mul_comm] using hf.mul (mild_const P _) (fun _ => hx)

lemma Mild.pow (hf : P.Mild f) (hn : ∀ i, 0 ≤ f i) (n : ℕ) :
    P.Mild (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using mild_const P 1
  | succ n h => simpa [pow_succ] using h.mul hf hn

/-- Polynomial multiplicities have mild log. -/
lemma mild_log_of_poly {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ i in P.U, 0 < f i ∧ f i ≤ C * P.eps i ^ (-r)) :
    P.Mild (fun i => Real.log (f i)) := by
  apply ((P.mild_const (Real.log C)).add
    (P.mild_neg_log_eps.const_mul hr)).of_eventually_le
  filter_upwards [h] with i hi
  apply (Real.log_le_log hi.1 hi.2).trans
  have hne := mul_ne_zero_iff.mp (hi.1.trans_le hi.2).ne'
  rw [Real.log_mul hne.1 hne.2, Real.log_rpow (P.eps_pos i), neg_mul, mul_neg]

lemma mild_iff_countable :
    P.Mild f ↔ ∀ n : ℕ, ∀ᶠ i in P.U,
      P.eps i ^ (1 / ((n : ℝ) + 1)) * f i ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h n
    exact h _ (by positivity) _ (by positivity)
  · intro h r hr c hc
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hr hc)
    obtain ⟨hnr,hnc⟩ := lt_min_iff.mp hn
    filter_upwards [h n, P.eps_zero.eventually (ge_mem_nhds one_pos)] with i hi hi'
    rcases le_total (f i) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (P.eps_pos i).le _) h).trans hc.le
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (P.eps_pos i) hi' hnr.le) h).trans (hi.trans hnc.le)

end Pace

/-- Dimension scale for normalizing total volumes. -/
@[ext] structure Bulk (ι : Type) where
  amt : ι → ℝ
  pos (i) : 0 < amt i

instance : CoeFun (Bulk ι) (fun _ => ι → ℝ) := ⟨Bulk.amt⟩

instance : Mul (Bulk ι) where
  mul d e := ⟨fun i => d i * e i, fun i => mul_pos (d.pos i) (e.pos i)⟩

@[simp] lemma Bulk.mul_apply (d e : Bulk ι) (i : ι) : (d * e) i = d i * e i := rfl

def Reg.bulk (X : Reg ι) : Bulk ι := ⟨X.dim, X.dim_pos⟩

@[simp] lemma Reg.bulk_apply (X : Reg ι) (i : ι) : X.bulk i = X.dim i := rfl

lemma Reg.bulk_prod (X Y : Reg ι) : (X.prod Y).bulk = X.bulk * Y.bulk := by
  ext
  simp

namespace Pace

/-- Dimension comparison: d = O(e). -/
def Fits (P : Pace ι) (d e : Bulk ι) : Prop :=
  ∃ x : ℝ, Tendsto (fun i => d i / e i) P.U (𝓝 x)

def ratio (P : Pace ι) (d e : Bulk ι) : ℝ :=
  limUnder P.U (fun i => d i / e i)

variable {P : Pace ι} {d e r : Bulk ι}

lemma Fits.limit (h : P.Fits d e) :
    Tendsto (fun i => d i / e i) P.U (𝓝 (P.ratio d e)) :=
  tendsto_nhds_limUnder h

lemma fits_of_bound {C : ℝ} (h : ∀ᶠ i in P.U, d i / e i ≤ C) : P.Fits d e := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    (P.U.map (fun i => d i / e i)) (le_principal_iff.mpr
      (show ∀ᶠ i in P.U, d i / e i ∈ Set.Icc 0 C from
        h.mono fun i hi => ⟨(div_pos (d.pos i) (e.pos i)).le, hi⟩))
  exact ⟨x,hx⟩

lemma fits_of_le (h : ∀ i, d i ≤ e i) : P.Fits d e :=
  fits_of_bound (.of_forall fun i => (div_le_one (e.pos i)).mpr (h i))

lemma fits_refl (P : Pace ι) (d : Bulk ι) : P.Fits d d := fits_of_le fun _ => le_rfl

lemma fits_of_eq (h : d = e) : P.Fits d e := h ▸ fits_refl _ _

lemma Fits.trans (h : P.Fits d e) (k : P.Fits e r) : P.Fits d r :=
  ⟨_, (h.limit.mul k.limit).congr (fun i => div_mul_div_cancel₀ (e.pos i).ne')⟩

lemma Fits.mul {d' e' : Bulk ι} (h : P.Fits d e) (k : P.Fits d' e') :
    P.Fits (d * d') (e * e') :=
  ⟨_, (h.limit.mul k.limit).congr (fun _ => div_mul_div_comm ..)⟩

lemma Mild.rescale {f : ι → ℝ} (h : P.Mild (fun i => f i / d i)) (he : P.Fits d e) :
    P.Mild (fun i => f i / e i) :=
  (h.mul (mild_of_tendsto he.limit)
    (fun i => (div_pos (d.pos i) (e.pos i)).le)).of_le
      (fun i => (div_mul_div_cancel₀ (d.pos i).ne').ge)

lemma Fits.tendsto_rescale {f : ι → ℝ} {x : ℝ} (he : P.Fits d e)
    (h : Tendsto (fun i => f i / d i) P.U (𝓝 x)) :
    Tendsto (fun i => f i / e i) P.U (𝓝 (x * P.ratio d e)) :=
  (h.mul he.limit).congr (fun i => div_mul_div_cancel₀ (d.pos i).ne')

open OAI.Analysis

lemma Fits.trim_rescale {f g : ι → ℝ} (he : P.Fits d e)
    (h : trim P.U (fun i => f i / d i) = trim P.U (fun i => g i / d i)) :
    trim P.U (fun i => f i / e i) = trim P.U (fun i => g i / e i) := by
  simp only [trim_eq_iff, ← sub_div] at h ⊢
  simpa only [zero_mul] using he.tendsto_rescale (f := fun i => f i - g i) h

lemma Fits.ratio_nonneg (h : P.Fits d e) : 0 ≤ P.ratio d e :=
  ge_of_tendsto' h.limit (fun i => (div_pos (d.pos i) (e.pos i)).le)

lemma Fits.ratio_mul (h : P.Fits d e) (k : P.Fits e r) :
    P.ratio d e * P.ratio e r = P.ratio d r :=
  tendsto_nhds_unique (k.tendsto_rescale h.limit) (h.trans k).limit

@[simp] lemma ratio_self (P : Pace ι) (d : Bulk ι) : P.ratio d d = 1 :=
  tendsto_nhds_unique (fits_refl P d).limit
    (tendsto_const_nhds.congr fun i => (div_self (d.pos i).ne').symm)

lemma Fits.ratio_pos (h : P.Fits d e) (k : P.Fits e d) : 0 < P.ratio d e := by
  have hh := h.ratio_mul k
  rw [ratio_self] at hh
  exact lt_of_le_of_ne h.ratio_nonneg (Ne.symm (left_ne_zero_of_mul_eq_one hh))
