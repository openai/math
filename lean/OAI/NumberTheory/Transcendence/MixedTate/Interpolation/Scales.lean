module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympOperations
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSaturation
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympPrice
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Law
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Filter Topology

namespace Scales

/-- Parameter growing to infinity. -/
def T : Fam ℕ := Step.index + 2

def B : Fam ℕ := 2^T

/-- Moderate losses: `x ≪[modest] 1` says `x` grows at most exponentially in `T`.
Use the strict comparison (`≪≪[modest]`) for negligible errors. -/
scoped notation "modest" => power (Nat.cast B)

/-- Threshold-scale for pruning. -/
def P : Fam ℕ := B^T

/-- Roughness threshold. -/
def Z : Fam ℕ := P^T

/-- Another large scale for exact residue matching. -/
def W : Fam ℕ := Z^T

/-- Spline width parameter before multiplying by the label scale. -/
def δ : Fam ℝ := (T : ℝ)⁻¹

def coreSize : Fam ℕ := W^8 * T.factorial
def width : Fam ℕ := coreSize * T

/-- Label scale. -/
def X : Fam ℕ := width * T

section
variable [Step]

instance : NeZero T := ⟨by unfold T; omega⟩
instance : NeZero B := by unfold B; infer_instance
instance : NeZero P := by unfold P; infer_instance
instance : NeZero Z := by unfold Z; infer_instance
instance : NeZero W := by unfold W; infer_instance
instance : NeZero coreSize :=
  ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (Nat.factorial_ne_zero _)⟩
instance : NeZero width := by unfold width; infer_instance
instance : NeZero X := by unfold X; infer_instance

theorem δ_pos : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_neZero T))

instance : NeZero δ := ⟨δ_pos.ne'⟩

theorem width_eq : (width : ℝ) = δ * X := by
  have := Nat.pos_of_neZero T
  simp only [δ, X, Nat.cast_mul]; field_simp

theorem coreSize_eq : (coreSize : ℝ) = δ^2 * X := by
  have := Nat.pos_of_neZero T
  simp only [δ, X, width, Nat.cast_mul]; field_simp

end

theorem tendsto_T : Tendsto (@T) steps atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_index

theorem divides_width {n : ℕ} (h : 0 < n) : Ev (n ∣ width) := by
  filter_upwards [tendsto_T.eventually (eventually_ge_atTop n)] with i hi
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial h hi) _) _

theorem largeT : Large ↑T := tendsto_natCast_atTop_atTop.comp tendsto_T

theorem largeB : Large ↑B := by
  simp only [B, Nat.cast_pow, Nat.cast_ofNat]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp tendsto_T

theorem logB : Ev (Real.log B = T * Real.log 2) :=
  always (by simp [B, Real.log_pow])

theorem gapTB : Gap ↑T ↑B := by
  apply (largeT.gap_iff largeB).mpr
  price [largeB.gap_log.small, logB, Real.log_pos one_lt_two]

theorem power_gap (n : Fam ℕ) (hn : Large ↑n) :
    Gap ↑n ↑(n ^ T) := by
  simp only [Nat.cast_pow]
  have hl : Large (↑n ^ T) := by
    apply tendsto_atTop_mono' _ _ hn
    filter_upwards [hn.ge 1] with i hi
    exact le_self_pow₀ hi (NeZero.ne _)
  apply (hn.gap_iff hl).mpr
  apply (price_subpower_one hl).mpr
  intro d hd
  filter_upwards [hn.ge 1,largeT.ge (1/d)] with i hi hi'
  rw [abs_of_nonneg (Nat.cast_nonneg _), ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  exact Real.self_le_rpow_of_one_le hi ((div_le_iff₀ hd).mp hi')

theorem gapBP : Gap ↑B ↑P := power_gap _ largeB
theorem largeP : Large ↑P := gapBP.right

theorem gapPZ : Gap ↑P ↑Z := power_gap _ largeP
theorem largeZ : Large ↑Z := gapPZ.right

theorem gapZW : Gap ↑Z ↑W := power_gap _ largeZ
theorem largeW : Large ↑W := gapZW.right

theorem logP : Ev (Real.log P = (T:ℝ)^2 * Real.log 2) := by
  filter_upwards [logB] with i hi
  simp [P, Real.log_pow, hi]; ring

theorem logZ : Ev (Real.log Z = (T:ℝ)^3 * Real.log 2) := by
  filter_upwards [logP] with i hi
  simp [Z, Real.log_pow, hi]; ring

theorem logW : Ev (Real.log W = (T:ℝ)^4 * Real.log 2) := by
  filter_upwards [logZ] with i hi
  simp [W, Real.log_pow, hi]; ring

theorem fac_le : Ev (T.factorial ≤ P) := always (by
  intro
  apply (Nat.factorial_le_pow _).trans
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)

theorem X_lo [Step] : W^8 ≤ X := by
  have h : W^8 ∣ X := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  exact Nat.le_of_dvd (Nat.pos_of_neZero _) h

theorem Xbound : ↑W^8 ≪[base] ↑X :=
  .of_le (always (by intro; positivity)) (always (by exact_mod_cast X_lo))

theorem largeX : Large ↑X := by price [largeW, Xbound]

theorem X_hi : Ev (X ≤ W^9) := by
  have hfa : Ev ((T.factorial : ℝ) ≤ P) := fac_le.mono fun _ hi => Nat.cast_le.mpr hi
  have hi : Ev ((X : ℝ) ≤ (W:ℝ)^9) := by
    simp only [X,width,coreSize,Nat.cast_mul,Nat.cast_pow]
    price [hfa, gapTB, gapBP, gapPZ, gapZW]
  exact hi.mono fun _ h => by exact_mod_cast h

theorem logX : Real.log X ≪[base] ↑T^4 := by
  have hi : Ev (Real.log X ≤ 9 * Real.log W) := X_hi.mono fun _ h => by
    have := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_neZero X)) (Nat.cast_le.mpr h)
    simpa [Real.log_pow]
  price [hi, largeX.log, logW]

theorem modestT : ↑T ≪[modest] 1 := by price [gapTB]
theorem modestB : ↑B ≪[modest] 1 := by price [largeB]

theorem hugeP : 1 ≪≪[modest] ↑P := by price [gapBP]
theorem hugeZ : 1 ≪≪[modest] ↑Z := by price [gapBP,gapPZ]
theorem hugeW : 1 ≪≪[modest] ↑W := by price [gapBP,gapPZ,gapZW]
theorem hugeX : 1 ≪≪[modest] ↑X := by price [hugeW,Xbound]

theorem gapZX : Gap ↑Z ↑X := by
  refine ⟨largeZ,largeX,le_subpower ?_⟩
  intro h
  have h' : power ↑X ≤ power ↑Z := largeX.power_le h
  price [h',gapZW,Xbound,largeX]

theorem smallδ : δ ≪≪[base] 1 := by price [largeT] unfold [δ]
theorem modestδ : δ ≍[modest] 1 := by price [largeT, modestT] unfold [δ]

theorem δ_specs : δ ≪≪[base] 1 ∧ δ ≍[modest] 1 ∧ Ev (0 < δ) :=
  ⟨smallδ,modestδ,always δ_pos⟩

theorem modest_width : ↑width ≍[modest] ↑X := by
  price [modestδ, always width_eq]

theorem modest_coreSize : ↑coreSize ≍[modest] ↑X := by
  price [modestδ, always coreSize_eq]

theorem gapBX : Gap ↑B ↑X := gapBP.trans (gapPZ.trans gapZX)

theorem gaps : Gap ↑T ↑B ∧ Gap ↑B ↑P ∧ Gap ↑P ↑Z ∧ Gap ↑Z ↑X :=
  ⟨gapTB,gapBP,gapPZ,gapZX⟩

variable {a : Fam ℝ}

/-- Characterize modest quantities. -/
theorem modest_iff : a ≪[modest] 1 ↔ ∃ n : ℕ, Ev (|a| ≤ (B:ℝ)^n) := by
  constructor
  · intro h
    obtain ⟨c,-,hc⟩ := (price_power_one largeB).mp h
    obtain ⟨n,hn⟩ := exists_nat_ge c
    refine ⟨n,?_⟩
    filter_upwards [hc, largeB.ge 1] with i hi hi'
    exact hi.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hi' hn)
  · rintro ⟨n,hn⟩
    exact Price.trans (.of_abs_le hn) (modestB.pow_bound n)

theorem negligible_iff :
    a ≪≪[modest] 1 ↔ ∀ n : ℕ, Ev ((B:ℝ)^n*|a| < 1) := by
  constructor
  · intro h n
    simpa using h.beats (modestB.pow_bound n)
  · intro h hn
    obtain ⟨c,-,hc⟩ := (price_power largeB).mp hn
    obtain ⟨n,hn⟩ := exists_nat_ge c
    obtain ⟨_,hi,hi',hb⟩ := (hc.and ((h n).and (largeB.ge 1))).exists
    rw [abs_one] at hi
    exact hi'.not_ge (hi.trans (mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hb hn) (abs_nonneg _)))

theorem modest_exp (h : a ≪[base] ↑T) : Real.exp a ≪[modest] 1 := by
  apply price_iff_exp.mpr
  refine ⟨a, ?_, always (by simp [Real.exp_pos, abs_of_pos])⟩
  obtain ⟨c,hc,hb⟩ := h.bound
  have hl := Real.log_pos (show (1:ℝ) < 2 from one_lt_two)
  intro _
  refine ⟨c / Real.log 2, by positivity, ?_⟩
  filter_upwards [hb,logB] with i hi hi'
  rw [hi', mul_comm _ (Real.log _), ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)] at hi
  exact (le_abs_self _).trans hi

theorem modest_const_pow {n : Fam ℕ} (h : ↑n ≪[base] ↑T) {c : ℝ} (hc : 0 < c) :
    c^n ≪[modest] 1 := by
  rw [← Real.exp_log hc]
  simp_rw [← Real.exp_nat_mul]
  exact modest_exp (by price [h])

theorem negligible_of_pow {a : Fam ℝ}
    (h : ∀ c : ℝ, 1 < c → c^T*a ≪≪[base] 1) : a ≪≪[modest] 1 := by
  apply negligible_iff.mpr
  intro n
  have hl := h (2^(n+1)) (one_lt_pow₀ one_lt_two (by omega))
  filter_upwards [hl.lt] with i hi
  rw [abs_mul, abs_of_pos (pow_pos (by positivity) _), pow_right_comm, abs_one] at hi
  apply lt_of_le_of_lt _ hi
  simp only [B,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)) (abs_nonneg _)

theorem log_of_price {a b : Fam ℝ} (ha : Ev (1 ≤ a))
    (hb : Large b) (h : a ≪[power b] 1) :
    Real.log a ≪[base] Real.log b := by
  obtain ⟨c,hc,hb'⟩ := (price_power_one hb).mp h
  apply price_base.mpr
  refine ⟨c,hc,?_⟩
  filter_upwards [ha,hb',hb.gt 1] with i hi hi' hb
  rw [abs_of_nonneg (Real.log_nonneg hi), abs_of_pos (Real.log_pos hb),
    ← Real.log_rpow (one_pos.trans hb)]
  exact Real.log_le_log (one_pos.trans_le hi) ((le_abs_self _).trans hi')

theorem log_of_polynomial {a : Fam ℝ} (ha : Ev (1 ≤ a))
    (h : a ≪[power ↑X] 1) : Real.log a ≪[base] ↑T^4 :=
  (log_of_price ha largeX h).trans logX

/-- A rough number has few prime factors; compare by taking logs. -/
theorem rough_exponent {n : Fam ℕ} {a : Fam ℝ}
    (hn : Ev ((Z:ℝ)^n ≤ a)) (h : a ≪[power ↑X] 1) : ↑n ≪[base] ↑T := by
  have hb := log_of_polynomial
    ((largeZ.ge 1).mono fun _ hi => one_le_pow₀ hi)
    (Price.trans (.of_le (always (by intro; positivity)) hn) h)
  simp only [Real.log_pow] at hb
  price [hb,logZ,largeT,Real.log_pos one_lt_two]

end Scales

/-! ## Asymptotics of averages -/

open Scales

section
variable {C : Cut} {x : Fam ℝ}
variable {A : Type*} {μ : Fam (Law A)} {f : Fam (A → ℝ)}

theorem ev_in_supp (μ : Fam (Law A)) : ∃ a : Fam A, Ev (a ∈ μ.supp) :=
  ev_exists.mp (always μ.nonempty)

theorem price_avg (h : ∀ a : Fam A, Ev (a ∈ μ.supp) → f a ≪[C] x) :
    μ.avg f ≪[C] x := by
  obtain ⟨a,ha,hm⟩ := ev_max (always μ.nonempty) (fun a => |f a|)
  refine Price.trans ?_ (h a ha)
  exact price_of_abs_le (hm.mono fun _ hi => μ.norm_avg_le (f := f) hi)

theorem saving_avg (h : ∀ a : Fam A, Ev (a ∈ μ.supp) → f a ≪≪[C] x) :
    μ.avg f ≪≪[C] x := by
  obtain ⟨a,ha,hm⟩ := ev_max (always μ.nonempty) (fun a => |f a|)
  refine Price.trans_saving ?_ (h a ha)
  exact price_of_abs_le (hm.mono fun _ hi => μ.norm_avg_le (f := f) hi)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fam (A → E)}

theorem price_norm_avg (h : ∀ a : Fam A, Ev (a ∈ μ.supp) → ‖u a‖ ≪[C] x) :
    ‖μ.avg u‖ ≪[C] x :=
  Price.trans (.of_norm_le (always (μ.norm_avg u))) (price_avg h)

theorem saving_norm_avg (h : ∀ a : Fam A, Ev (a ∈ μ.supp) → ‖u a‖ ≪≪[C] x) :
    ‖μ.avg u‖ ≪≪[C] x :=
  Price.trans_saving (.of_norm_le (always (μ.norm_avg u))) (saving_avg h)

/-- Extract a fixed bound from big-O on sequences (also works
when the sets over which we want uniformity aren't finite). -/
theorem price_uniform_base {g : Fam (A → ℝ)} {p : Fam (A → Prop)}
    (h : ∀ a : Fam A, Ev (p a) → f a ≪[base] g a) :
    ∃ c : ℝ, 0 < c ∧ Ev (∀ a, p a → |f a| ≤ c * |g a|) := by
  by_contra! hn
  have he (n : ℕ) : Ev (∃ a, p a ∧ ((n:ℝ)+1)*|g a| < |f a|) :=
    hn _ (by positivity)
  obtain ⟨n,hn,h'⟩ := overspill he
  obtain ⟨a,ha⟩ := ev_exists.mp h'
  obtain ⟨c,-,hc⟩ := (h a (ev_and.mp ha).1).bound
  have hm : Large ↑n := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨_,hi,hi',hi''⟩ := (ha.and (hc.and (hm.ge c))).exists
  exact hi.2.not_ge (hi'.trans (mul_le_mul_of_nonneg_right
    (hi''.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)))

end

abbrev ToLimit {A : Type*} [TopologicalSpace A] (f : Fam A) (a : A) :=
  Tendsto (@f) steps (𝓝 a)

/-! ## Dominated convergence variant

We sum over a finite set that grows with step. These sets embed in a fixed
ambient index set via a coding map. Thus we can talk about a limiting
series over the ambient set.

For application of dominated convergence there is a summable candidate
dominator on the ambient set. We won't need it to work perfectly. Rather,
we ask for the following. Given any sequence of subsets of **significant**
mass (sum of norms), some term there is bounded, up to a constant factor,
by the dominator.

We prove there is then a constant outside of which the total mass itself
vanishes in the limit.
-/

open Finset

section
variable {A J E : Type*} [NormedAddCommGroup E]

private theorem clip {s : Fam (Finset A)} {f : Fam (A → E)} {d : Fam (A → ℝ)}
    (hd : Ev (∀ a, 0 ≤ d a))
    (h : ∀ r : Fam (Finset A), Ev (r ⊆ s) → (1 ≪[modest] ∑ a ∈ r, ‖f a‖) →
      ∃ a : Fam A, Ev (a ∈ r) ∧ ‖f a‖ ≪[base] d a) :
    ∃ c : ℝ, 0 < c ∧
      (∑ a ∈ s with c * d a < ‖f a‖, ‖f a‖) ≪≪[base] 1 := by
  by_contra! hn
  let bad : Fam (ℕ → Finset A) :=
    fun n => s.filter fun a => ((n:ℝ)+1)*d a < ‖f a‖
  let mass : Fam (ℕ → ℝ) := fun n => ∑ a ∈ bad n, ‖f a‖
  have hm (n : ℕ) : Ev ((B:ℝ)⁻¹ < mass n) := by
    have hlo : 1 ≪[base] mass n := not_saving.mp (hn ((n:ℝ)+1) (by positivity))
    have h0 : Ev (0 ≤ mass n) := always (sum_nonneg fun _ _ => norm_nonneg _)
    price [hlo,h0,largeB]
  obtain ⟨n,hn,hm'⟩ := overspill hm
  obtain ⟨a,ha,hb⟩ := h (bad n) (always (by intro; exact filter_subset ..))
    (show 1 ≪[modest] mass n by price [hm',largeB])
  obtain ⟨c,-,hc⟩ := hb.bound
  have hl : Large ↑n := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨_,hi,hdi,hci,hni⟩ := (ha.and (hd.and (hc.and (hl.ge c)))).exists
  rw [abs_norm, abs_of_nonneg (hdi a)] at hci
  exact (mem_filter.mp hi).2.not_ge (hci.trans (mul_le_mul_of_nonneg_right
    (hni.trans (le_add_of_nonneg_right zero_le_one)) (hdi a)))

open Classical in
private def pushCode (s : Finset A) (f : A → E) (code : A → J) (j : J) : E :=
  ∑ a ∈ s with code a = j, f a

private theorem pushCode_of_mem {s : Finset A} {f : A → E} {code : A → J}
    (hi : Set.InjOn code s) {a : A} (ha : a ∈ s) : pushCode s f code (code a) = f a := by
  classical
  exact sum_eq_single_of_mem a (mem_filter.mpr ⟨ha,rfl⟩) (fun b hb hn => by
    obtain ⟨hb',e⟩ := mem_filter.mp hb
    exact (hn (hi hb' ha e)).elim)

private theorem pushCode_zero {s : Finset A} {f : A → E} {code : A → J} {j}
    (h : ∀ a ∈ s, code a ≠ j) : pushCode s f code j = 0 :=
  sum_eq_zero fun a ha => by
    classical
    obtain ⟨ha',e⟩ := mem_filter.mp ha
    exact (h _ ha' e).elim

private theorem pushCode_tsum (s : Finset A) (f : A → E) (code : A → J) :
    ∑' j, pushCode s f code j = ∑ a ∈ s, f a := by
  classical
  rw [tsum_eq_sum (s := s.image code)]
  · exact sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem code ha) _
  · exact fun j hj => pushCode_zero fun a ha e => hj (mem_image.mpr ⟨_,ha,e⟩)

/-- Coded dominated convergence. The local limit hypothesis allows each code
to arise either from a term with given limit, or to be unused with zero prescribed limit. -/
theorem coded_convergence [CompleteSpace E]
    (s : Fam (Finset A)) (f : Fam (A → E)) (code : Fam (A → J))
    (hi : Ev (Set.InjOn code s)) (g : J → E)
    (hl : ∀ j : J,
      (∃ a : Fam A, Ev (a ∈ s ∧ code a = j) ∧ ToLimit (f a) (g j)) ∨
      (Ev (∀ a ∈ s, code a ≠ j) ∧ g j = 0))
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j) (hs : Summable d)
    (h : ∀ r : Fam (Finset A), Ev (r ⊆ s) → (1 ≪[modest] ∑ a ∈ r, ‖f a‖) →
      ∃ a : Fam A, Ev (a ∈ r) ∧ ‖f a‖ ≪[base] d (code a)) :
    Summable g ∧ ToLimit (∑ a ∈ s, f a) (∑' j, g j) := by
  obtain ⟨c,hc,hb⟩ := clip (d := fun a => d (code a)) (always (fun _ => hd _)) h
  let good : Fam (A → E) := fun a => if c * d (code a) < ‖f a‖ then 0 else f a
  let F : Fam (J → E) := pushCode s good code
  have hdiff : (∑ a ∈ s, ‖good a - f a‖) ≪≪[base] 1 :=
    hb.congr_left (always (by
      intro
      rw [sum_filter]
      exact sum_congr rfl fun a _ => by simp only [good]; split <;> simp))
  have hbound : Ev (∀ j, ‖F j‖ ≤ c * d j) := by
    filter_upwards [hi] with i hi j
    by_cases hj : ∃ a ∈ s, code a = j
    · obtain ⟨a,ha,rfl⟩ := hj
      rw [show F (code a) = good a from pushCode_of_mem hi ha]
      simp only [good]
      split
      · simpa using mul_nonneg hc.le (hd (code a))
      · exact le_of_not_gt ‹_›
    · push Not at hj
      rw [show F j = 0 from pushCode_zero hj, norm_zero]
      exact mul_nonneg hc.le (hd j)
  have hlim (j) : ToLimit (F j) (g j) := by
    rcases hl j with ⟨a,ha,hf⟩|⟨hj,hg⟩
    · have e : ‖F j - f a‖ ≪≪[base] 1 := by
        refine Price.trans_saving (.of_norm_le ?_) hdiff
        filter_upwards [hi, ha] with i hi ha
        rw [← ha.2, show F (code a) = good a from pushCode_of_mem hi ha.1]
        exact single_le_sum (f := fun a => ‖good a - f a‖) (fun _ _ => norm_nonneg _) ha.1
      simpa using e.tendsto_of_norm.add hf
    · rw [hg]
      exact tendsto_const_nhds.congr' (hj.mono fun _ hi => (pushCode_zero hi).symm)
  refine ⟨(hs.mul_left c).of_norm_bounded
    (fun j => le_of_tendsto (hlim j).norm (hbound.mono fun _ hi => hi j)), ?_⟩
  have main := tendsto_tsum_of_dominated_convergence (f := @F) (hs.mul_left c) hlim hbound
  have difflim : ToLimit (∑ a ∈ s, (good a - f a)) 0 :=
    Saving.tendsto_of_norm (Saving.norm_sum hdiff)
  simpa [F,pushCode_tsum,sum_sub_distrib] using main.sub difflim

end

/-! ## A small sum of reciprocals of primes

For the saving needed at our roughness scale, we include the short
argument of taking a fixed power of the sum, and comparing against
the harmonic series.
-/

theorem prime_reciprocal_pow (s : Finset ℕ) (N : ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ p ≤ N) (k : ℕ) :
    (∑ p ∈ s, (p:ℝ)⁻¹)^k ≤ k^k * (1 + Real.log ((N:ℝ)^k)) := by
  let S := Fintype.piFinset (fun _ : Fin k => s)
  let g (p : Fin k → ℕ) := ∏ i, p i
  have hf (p) (hp : p ∈ S) i := h _ (Fintype.mem_piFinset.mp hp i)
  have hm (p) (hp : p ∈ S) : g p ∈ Icc 1 (N^k) := by
    refine mem_Icc.mpr ⟨prod_pos fun _ _ => (hf _ hp _).1.pos, ?_⟩
    simpa using Finset.prod_le_prod (s := univ) (fun i _ => (hf p hp i).2)
  have hc (d) : #(S.filter fun p => g p = d) ≤ k^k := by
    rcases (S.filter fun p => g p = d).eq_empty_or_nonempty with he | ⟨p,hp⟩
    · simp [he]
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    apply le_trans (card_le_card (t := Fintype.piFinset (fun _ => univ.image p)) ?_)
    · rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
      exact Nat.pow_le_pow_left (by simpa using card_image_le (f := p) (s := univ)) _
    intro q hq
    obtain ⟨hq,e'⟩ := mem_filter.mp hq
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hd : q i ∣ g p := by
      rw [e,← e']
      exact dvd_prod_of_mem q (mem_univ i)
    obtain ⟨j,hj,hd⟩ := ((hf q hq i).1.prime.dvd_finsetProd_iff p).mp hd
    exact mem_image.mpr ⟨j,hj,
      ((Nat.prime_dvd_prime_iff_eq (hf q hq i).1 (hf p hp j).1).mp hd).symm⟩
  calc
    _ = ∑ p ∈ S, (g p:ℝ)⁻¹ := by
        simpa [g,S] using prod_univ_sum (fun _ : Fin k => s) (fun _ n => (n:ℝ)⁻¹)
    _ ≤ k^k * ∑ d ∈ Icc 1 (N^k), (d:ℝ)⁻¹ := by
        rw [← sum_fiberwise_of_maps_to hm, mul_sum]
        refine sum_le_sum fun d _ => ?_
        apply le_trans (sum_le_card_nsmul _ _ (d:ℝ)⁻¹
            (fun p hp => by rw [(mem_filter.mp hp).2]))
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc d) (by positivity)
    _ ≤ _ := by
        gcongr
        simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log (N^k)

theorem sum_prime_reciprocal (s : Fam (Finset ℕ)) (h : Ev (∀ p ∈ s, p.Prime ∧ p ≤ Z)) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≪≪[base] ↑T := by
  have h' : Ev ((∑ p ∈ s, (p:ℝ)⁻¹)^4 ≤
      (4:ℝ)^4 * (1 + 4 * Real.log Z)) :=
    h.mono fun _ hi => by simpa [Real.log_pow] using prime_reciprocal_pow s Z hi 4
  price [h', logZ, largeT]


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
