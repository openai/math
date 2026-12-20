module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Echo
public import Mathlib.NumberTheory.LSeries.Injectivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Expanding an echo as a Dirichlet series. -/

open DirSeries Filter
open scoped Topology ComplexConjugate

namespace Echo

abbrev Word := Σ n : ℕ, Fin n → PP

private lemma tensor {𝕜 : Type} [RCLike 𝕜] [FiniteDimensional ℝ 𝕜] {f : PP → 𝕜} {z : 𝕜}
    (h : HasSum f z) (n : ℕ) : HasSum (fun w : Fin n → PP ↦ ∏ i, f (w i)) (z^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ ↦ PP)).hasSum_iff]
    apply (h.mul ih (h.summable.norm.mul_norm ih.summable.norm).of_norm).congr_fun
    rintro ⟨x,w⟩
    simp [Fin.prod_univ_succ]

private lemma expansion {f : PP → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (fun w : Word ↦ (∏ i, f (w.2 i)) / w.1.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine HasSum.sigma_of_hasSum (NormedSpace.expSeries_div_hasSum_exp z) ?_ ?_
  · intro n
    exact (tensor h n).div_const (n.factorial : ℂ)
  apply Summable.of_norm
  simp only [norm_div,norm_prod,Complex.norm_natCast]
  let h' := fun n ↦ (tensor h.summable.norm.hasSum n).div_const (n.factorial : ℝ)
  exact (summable_sigma_of_nonneg (fun w ↦ by positivity)).mpr
    ⟨fun n ↦ (h' n).summable, (NormedSpace.expSeries_div_hasSum_exp _).summable.congr
      (fun n ↦ (h' n).tsum_eq.symm)⟩

end Echo

lemma sum_fiber {α β : Type*} {f : α → ℂ} {w : β → ℂ} {z : ℂ} (p : α → β)
    (h : HasSum (fun a ↦ f a * w (p a)) z) :
    HasSum (fun b ↦ (∑' a : {a // p a = b}, f a.val) * w b) z := by
  have hh := (Equiv.sigmaFiberEquiv p).hasSum_iff.mpr h
  refine hh.sigma (fun b ↦ ?_)
  have hb := hh.summable.sigma_factor b
  rw [← tsum_mul_right]
  let g (a : {a // p a = b}) := f a.val * w (p a.val)
  have : ∑' a : {a // p a = b}, f a.val * w b = ∑' a, g a :=
    tsum_congr fun a ↦ by unfold g; rw [a.prop]
  rw [this]
  exact hb.hasSum

lemma wt_prod {ι : Type*} (s : ℂ) (t : Finset ι) (n : ι → ℕ) (pos : ∀ i, 0 < n i) :
    wt s (∏ i ∈ t, n i) = ∏ i ∈ t, wt s (n i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, wt_mul _ (pos _) (Finset.prod_pos (fun i _ ↦ pos i)),
      Finset.prod_insert hi, ih]

namespace Echo

variable (E : Echo)

def wordN (w : Word) := ∏ i, ppn (w.2 i)

def wordWt (w : Word) := (∏ i, E.logWt (w.2 i)) / w.1.factorial

def coeff (n : ℕ) := ∑' w : {w // wordN w = n}, E.wordWt w

lemma hasSum {s : ℂ} (h : 1 < s.re) :
    HasSum (fun n ↦ E.coeff n * wt s n) (E.L s) := by
  apply sum_fiber (f := E.wordWt) wordN
  refine (expansion (E.log_abs h).hasSum).congr_fun fun w ↦ ?_
  rw [wordWt,wordN,wt_prod _ _ _ (fun _ ↦ ppn_pos _), div_mul_eq_mul_div,
    ← Finset.prod_mul_distrib]
  simp_rw [term,wt,ppn_log]

@[simp] lemma coeff_zero : E.coeff 0 = 0 := by
  have : IsEmpty {w // wordN w = 0} :=
    ⟨fun w ↦ (show 0 < wordN w.val from Finset.prod_pos (fun _ _ ↦ ppn_pos _)).ne' w.prop⟩
  simp [coeff]

lemma twist_coeff (χ : MultWt) (n : ℕ) :
    (twist χ E).coeff n = χ n * E.coeff n := by
  rw [coeff,coeff,← tsum_mul_left]
  apply tsum_congr
  rintro ⟨w,rfl⟩
  change (twist χ E).wordWt w = χ (wordN w) * E.wordWt w
  rw [wordWt,wordN,wordWt,map_prod,← mul_div_assoc,← Finset.prod_mul_distrib]
  simp [logWt,twist_apply,mul_div_assoc]

open scoped ComplexOrder in
lemma coeff_nn (h : ∀ q, 0 ≤ E q) (n : ℕ) : 0 ≤ E.coeff n :=
  tsum_nonneg (fun _ ↦ div_nonneg
    (Finset.prod_nonneg (fun _ _ ↦ div_nonneg (h _) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _))

@[simp] lemma coeff_one : E.coeff 1 = 1 := by
  let w : {w // wordN w = 1} := ⟨⟨0,finZeroElim⟩,by simp [wordN]⟩
  rw [coeff,tsum_eq_single w]
  · simp [w,wordWt]
  rintro ⟨⟨n,f⟩,h⟩ ne
  exfalso
  cases n with
  | zero =>
    refine ne (Subtype.ext ?_)
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  | succ n =>
    rw [wordN] at h
    change ∏ i, ppn (f i) = 1 at h
    rw [Fin.prod_univ_succ] at h
    exact (ppn_one _).ne' (mul_eq_one.mp h).1

end Echo

lemma wt_cpow (s : ℂ) {n : ℕ} (h : n ≠ 0) : wt s n = (n : ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h), wt, mul_comm,
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast]

lemma lSeries_of_hasSum {f : ℕ → ℂ} (hf : f 0 = 0) {s z : ℂ}
    (h : HasSum (fun n ↦ f n * wt s n) z) : LSeriesHasSum f s z :=
  h.congr_fun fun n ↦ by
    rw [LSeries.term_def₀ hf]
    by_cases h : n = 0
    · simp [h,hf]
    rw [wt_cpow s h]

lemma Echo.lSeries (E : Echo) {s : ℂ} (h : 1 < s.re) : LSeriesHasSum E.coeff s (E.L s) :=
  lSeries_of_hasSum E.coeff_zero (E.hasSum h)

lemma Echo.coeff_eq (E : Echo) {f : ℕ → ℂ} (hf : f 0 = 0)
    (h : ∀ s : ℂ, 1 < s.re → HasSum (fun n ↦ f n * wt s n) (E.L s))
    (n : ℕ) : E.coeff n = f n := by
  by_cases hn : n = 0
  · simp [hn,hf]
  have l := fun s hs ↦ lSeries_of_hasSum hf (h s hs)
  apply LSeries.eq_of_LSeries_eventually_eq
    ((E.lSeries (s := 2) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _))
    ((l 2 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) _ hn
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (E.lSeries hx).LSeries_eq.trans (l x hx).LSeries_eq.symm

def pushCoeff (d : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if d ∣ n then f (n/d) else 0

lemma push_mul {d : ℕ} (hd : 0 < d) (f : ℕ → ℂ) (n : ℕ) :
    pushCoeff d f (d*n) = f n := by simp [pushCoeff, Nat.mul_div_cancel_left n hd]

lemma hasSum_push {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : f 0 = 0) {s z : ℂ}
    (h : HasSum (fun n ↦ f n * wt s n) z) :
    HasSum (fun n ↦ pushCoeff d f n * wt s n) (z * wt s d) := by
  have inj : Function.Injective (d * ·) := fun _ _ ↦ Nat.eq_of_mul_eq_mul_left hd
  rw [← inj.hasSum_iff]
  · refine (h.mul_right _).congr_fun fun n ↦ ?_
    rw [Function.comp_apply,push_mul hd]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [hf]
    rw [wt_mul s hd hn,mul_comm (wt s d), ← mul_assoc]
  intro n hn
  have : ¬ d ∣ n := fun ⟨m,e⟩ ↦ hn ⟨_,e.symm⟩
  simp [pushCoeff,this]

lemma Echo.coeff_fade (E : Echo) (p : Nat.Primes)
    (h : ∀ q : PP, q.p = p → E q = 0) {n : ℕ} (d : p.val ∣ n) :
    E.coeff n = 0 := by
  have eq : twist (MultWt.skip p) E = E := ext fun q ↦ by
    rw [twist_apply,MultWt.skip_ppn]
    split <;> simp [*]
  rw [← eq,twist_coeff,MultWt.skip_eq,ite_eq_left d,zero_mul]
