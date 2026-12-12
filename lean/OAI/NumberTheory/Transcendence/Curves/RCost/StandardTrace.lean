module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # Detecting sections with traces

At any place (including archimedean), the spectral norm of a
section can be tested with rational linear forms of the type
`x ↦ coefficient_i(Tr(z x))`, with `z` itself regular of spectral norm
at most one. At each fixed place the cost is polynomial in degree and twist. (At good reduction we'll see separately there need
be no loss at all.)

We will use this to compare determinants at the rational and algebraic
levels without analyzing extensions of local lattices.
-/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Curves.RCost.BoundsArithmetic

section PowerSum
open MvPolynomial

variable {F ι : Type*} [NormedField F] [Fintype ι] (z : ι → F)

private lemma large_power₀ (i : ι) (hz : z i = -1)
    (hF : ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ) * ‖(k:F)‖) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧
      1 ≤ (Fintype.card ι + 1 : ℝ)^3 * ‖∑ i, z i ^ k‖ := by
  let d := Fintype.card ι
  let D := (d:ℝ) + 1
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨i⟩
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  let e j := eval z (esymm ι F j)
  have e0 : e 0 = 1 := by simp [e]
  have esum : ∑ j ∈ range (d+1), e j = 0 := by
    calc
      _ = ∏ i, (1+z i) := by
        rw [prod_one_add, sum_powerset]
        simp [e, d, esymm, map_sum, map_prod]
      _ = 0 := prod_eq_zero (mem_univ i) (by simp [hz])
  rw [sum_range_succ', e0, ← eq_neg_iff_add_eq_zero] at esum
  obtain ⟨t,tm,tmax⟩ := exists_max_image (Ioc 0 d) (fun t => ‖e t‖) (nonempty_Ioc.mpr hd)
  rw [mem_Ioc] at tm
  have one : 1 ≤ D * ‖e t‖ := by
    have h := norm_sum_le_of_le (range d) (f := fun j => e (j+1))
      (fun j hj => tmax _ (mem_Ioc.mpr ⟨Nat.succ_pos _, mem_range.mp hj⟩))
    simp [esum] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have pos : 0 < ‖e t‖ := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one one)
    (zero_le_one.trans hD)
  have aux (j : ℕ) (hj : j ≤ d) : ‖e j‖ ≤ D * ‖e t‖ := by
    rcases j.eq_zero_or_pos with rfl|hj'
    · rwa [e0, norm_one]
    · exact (tmax j (mem_Ioc.mpr ⟨hj',hj⟩)).trans (le_mul_of_one_le_left pos.le hD)
  let p j := ∑ i, z i ^ j
  obtain ⟨k,km,kmax⟩ := exists_max_image (Ioc 0 d) (fun j => ‖p j‖) (nonempty_Ioc.mpr hd)
  let s := (HasAntidiagonal.antidiagonal t).filter fun a => a.1 < t
  have hs : (#s : ℝ) ≤ D := by
    simp only [D]
    exact_mod_cast (card_filter_le ..).trans (show #(HasAntidiagonal.antidiagonal t) ≤ d+1 by simpa using tm.2)
  have heq : (t:F) * e t = (-1) ^ (t+1) *
      ∑ a ∈ s, (-1)^a.1 * e a.1 * p a.2 := by
    simpa only [psum,map_mul,map_sum,map_pow,map_neg,map_one,map_natCast,eval_X]
      using congrArg (eval z) (mul_esymm_eq_sum ι F t)
  rw [mem_Ioc] at km
  refine ⟨k,km.1,km.2,?_⟩
  apply le_of_mul_le_mul_right _ pos
  change _ ≤ D^3 * ‖p k‖ * ‖e t‖
  calc
    _ ≤ (D * ‖(t:F)‖) * ‖e t‖ := by
      apply mul_le_mul_of_nonneg_right _ pos.le
      exact (hF t tm.1).trans (mul_le_mul_of_nonneg_right
        (le_add_of_le_of_nonneg (by exact_mod_cast tm.2) zero_le_one) (norm_nonneg _))
    _ ≤ D * ∑ _a ∈ s, D * ‖e t‖ * ‖p k‖ := by
      rw [mul_assoc, ← norm_mul, heq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      apply mul_le_mul_of_nonneg_left (norm_sum_le_of_le s ?_) (by positivity)
      intro a ha
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul (aux a.1 (by omega))
        (kmax _ (mem_Ioc.mpr (by omega))) (norm_nonneg _) (by positivity)
    _ ≤ D * (D * (D * ‖e t‖ * ‖p k‖)) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by ring

/-- Some power sum is quantitatively large. -/
lemma large_power (i : ι)
    (hF : ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ) * ‖(k:F)‖) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧
      ‖z i‖ ^ k ≤ (Fintype.card ι + 1 : ℝ)^3 * ‖∑ i, z i ^ k‖ := by
  by_cases hi : z i = 0
  · exact ⟨1, one_pos, Fintype.card_pos_iff.mpr ⟨i⟩, by
      rw [hi, norm_zero, pow_one]; positivity⟩
  obtain ⟨k,hk,hkd,h⟩ := large_power₀ (fun j => z j / -(z i)) i (by simp [hi]) hF
  simp only [div_pow, ← Finset.sum_div, norm_div, norm_pow, norm_neg, ← mul_div_assoc] at h
  exact ⟨k,hk,hkd,(one_le_div (pow_pos (norm_pos_iff.mpr hi) _)).mp h⟩

end PowerSum

open Arith

/-- A bound on local rounding loss. -/
def gap (v : Place ℚ) := v.abv v.exists_one_lt_abv.choose

lemma one_lt_gap (v : Place ℚ) : 1 < gap v := v.exists_one_lt_abv.choose_spec

lemma round_down (v : Place ℚ) {r : ℝ} (hr : 0 < r) :
    ∃ q, v.abv q ≤ r ∧ r ≤ v.abv q * gap v := by
  obtain ⟨k,h,h'⟩ := exists_mem_Ico_zpow hr (one_lt_gap v)
  rw [zpow_add_one₀ (ne_of_gt (zero_lt_one.trans (one_lt_gap v)))] at h'
  exact ⟨v.exists_one_lt_abv.choose ^ k, by rw [map_zpow₀]; exact ⟨h,h'.le⟩⟩

lemma round_up (v : Place ℚ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q, r ≤ v.abv q ∧ v.abv q ≤ r * gap v := by
  rcases hr.eq_or_lt with h|h
  · subst r; exact ⟨0, by simp⟩
  obtain ⟨q,hq,hq'⟩ := round_down v h
  exact ⟨q * v.exists_one_lt_abv.choose, by rw [map_mul]; exact ⟨hq',
    mul_le_mul_of_nonneg_right hq (v.abv.nonneg _)⟩⟩

lemma nat_mul_abv_ge (v : Place ℚ) {n : ℕ} (hn : 0 < n) :
    1 ≤ (n:ℝ) * v.abv n := by
  cases v with
  | inf w =>
    change 1 ≤ (n:ℝ) * w n
    rw [w.map_natCast]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hn)
  | fin w =>
    let p := w.resPrime.val
    have : Fact p.Prime := ⟨w.resPrime.property⟩
    have hp := (Fact.out : p.Prime).pos
    let v : PPlace ℚ p := ⟨w,rfl⟩
    have e : (Place.fin w).abv n = ‖(n : ℚ_[p])‖ := by
      simpa using v.abv_ratCast n
    rw [e, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'), Padic.valuation_natCast,
      zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p:=p))

attribute [local instance] primes_fact

/-- The embedding at a place of ℚ. -/
abbrev inc (v : Place ℚ) : ℚ →+* completedAt v.base :=
  algebraMap _ _

@[simp] lemma norm_inc (v : Place ℚ) (r : ℚ) : ‖inc v r‖ = v.abv r := by
  cases v with
  | inf w =>
    change ‖algebraMap ℚ ℂ r‖ = w r
    have e : algebraMap ℚ ℂ = w.embedding := Subsingleton.elim _ _
    rw [e, w.norm_embedding_eq]
  | fin w =>
    let p := w.resPrime.val
    let v : PPlace ℚ p := ⟨w,rfl⟩
    have e : inc v.place = (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℚ ℚ_[p]) :=
      Subsingleton.elim _ _
    change ‖inc v.place r‖ = _
    rw [e]
    change ‖algebraMap ℚ_[p] ℂ_[p] r‖ = v.val.abv r
    rw [norm_algebraMap']
    simpa using (v.abv_ratCast r).symm

open Cover
open scoped Polynomial

variable {L : Line ℚ}

/-- Reference gauge. -/
def g (A : Cover L) (n : ℕ) (v : Place ℚ) (x : A.W n) : ℝ :=
  A.spectral (inc v) x

/-- A trace test functional. -/
def test (A : Cover L) (n : ℕ) (z : A) (i : ℕ) :
    A.W n →ₗ[ℚ] ℚ :=
  Polynomial.lcoeff ℚ i ∘ₗ A.tracePoly ∘ₗ LinearMap.mulLeft ℚ z ∘ₗ (A.W n).subtype

/-- Effective trace detection with a specified loss. -/
def Detects (A : Cover L) (n : ℕ) (v : Place ℚ) (loss : ℝ) : Prop :=
  ∀ x, ∃ z ∈ A.reg, A.spectral (inc v) z ≤ 1 ∧
    ∃ i, g A n v x ≤ loss * v.abv (test A n z i x)

variable {A : Cover L} {n : ℕ} {v : Place ℚ}

lemma test_def (z : A) (i : ℕ) (x : A.W n) :
    test A n z i x = (A.tracePoly (z * x)).coeff i := rfl

lemma Detects.mono {a b : ℝ} (h : Detects A n v a) (hab : a ≤ b) : Detects A n v b := by
  intro x
  obtain ⟨z,hz,hz',i,hi⟩ := h x
  exact ⟨z,hz,hz',i,hi.trans (mul_le_mul_of_nonneg_right hab (v.abv.nonneg _))⟩

lemma detects_of_pos {loss : ℝ}
    (h : ∀ x, 0 < g A n v x →
      ∃ z ∈ A.reg, A.spectral (inc v) z ≤ 1 ∧
      ∃ i, g A n v x ≤ loss * v.abv (test A n z i x)) :
    Detects A n v loss := by
  intro x
  rcases le_or_gt (g A n v x) 0 with h0|h0
  · exact ⟨0, A.reg.zero_mem, by simp, 0, by simpa [test_def]⟩
  · exact h x h0

lemma spec_near (x : A.W n) (hx : 0 < g A n v x) :
    ∃ p : A.Pt (inc v), ‖A.z p‖ ≤ 1 ∧
      ∀ k ≤ A.deg, (g A n v x)^k ≤ 2 * ‖p x‖^k := by
  let a := (2:ℝ)^((↑(A.deg+1):ℝ)⁻¹)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have : ∃ p : A.Pt (inc v), ‖A.z p‖ ≤ 1 ∧ g A n v x / a < ‖p x‖ := by
    by_contra! h
    exact (div_lt_self hx ha).not_ge (spectral_le (by positivity) h)
  obtain ⟨p,hp,hp'⟩ := this
  refine ⟨p,hp,fun k hk => ?_⟩
  rw [div_lt_iff₀' (by positivity)] at hp'
  refine (pow_le_pow_left₀ hx.le hp'.le _).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (pow_le_pow_right₀ ha.le (hk.trans (Nat.le_succ _))).trans_eq
    (Real.rpow_inv_natCast_pow (by norm_num) (by simp))

section
variable {ι : Type} (F : A.Frame ι)
include F

private lemma find_coeff (p : A.Pt (inc v)) (hp : ‖A.z p‖ ≤ 1) (x : A.W n) :
    ∃ k, 0 < k ∧ k ≤ A.deg ∧ ∃ i,
      ‖p x‖^k ≤ (A.deg+1 : ℝ)^4 * (n+1 : ℝ) * v.abv ((A.tracePoly (x.val^k)).coeff i) := by
  obtain ⟨k,hk,hkd,h⟩ := large_power (fun s : A.Fiber (inc v) (A.z p) => s.val x) ⟨p,rfl⟩
    (fun k hk => by simpa only [← norm_inc, map_natCast] using nat_mul_abv_ge v hk)
  have hs := A.isSplitting (A.eval_isUnit p).ne_zero
  rw [hs.card] at hkd h
  simp_rw [← map_pow] at h
  rw [← hs.trace, ← F.eval₂_tracePoly _ (A.reg.pow_mem x.prop.1 k), L.eval_t] at h
  have hxpow (l : ℕ) : x.val^l ∈ A.W (n*l) := by
    induction l with
    | zero => simpa using A.one_mem_W
    | succ l ih => simpa [pow_succ, mul_add] using mul_mem_W ih x.prop
  let P := A.tracePoly (x.val^k)
  have hP : P.natDegree < n*k+1 := by
    by_cases hP : P = 0
    · simp [hP]
    · exact Nat.lt_succ_of_le (by exact_mod_cast F.tracePoly_degree (hxpow k) hP)
  obtain ⟨i,_,hi⟩ := exists_max_image (range (n*k+1)) (fun i => v.abv (P.coeff i))
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have e : ‖P.eval₂ (inc v) (A.z p)‖ ≤ (n*k+1 : ℝ) * v.abv (P.coeff i) := by
    rw [Polynomial.eval₂_eq_sum_range' _ hP]
    refine (norm_sum_le_of_le (n:=fun _ => v.abv (P.coeff i)) _ ?_).trans (by simp)
    intro j hj
    rw [norm_mul,norm_inc,norm_pow]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans (hi _ hj)
  refine ⟨k,hk,hkd,i,h.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)⟩
  rw [← mul_assoc, pow_succ' _ 3]
  refine mul_le_mul_of_nonneg_right ?_ (v.abv.nonneg _)
  have hk' : (k:ℝ) ≤ A.deg := by exact_mod_cast hkd
  rw [mul_comm _ ((A.deg+1 : ℝ)^3), mul_assoc]
  gcongr
  nlinarith

lemma detects (v : Place ℚ) (n : ℕ) :
    Detects A n v (2 * gap v * (A.deg+1 : ℝ)^4 * (n+1 : ℝ)) := by
  apply detects_of_pos
  intro x hx
  let M := g A n v x
  change 0 < M at hx
  obtain ⟨p,hp,h⟩ := spec_near x hx
  obtain ⟨k,hk,hkd,i,hi⟩ := find_coeff F p hp x
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨q,hq,hq'⟩ := round_down v (r:=1/(M^j)) (by positivity)
  have hxj := A.reg.pow_mem x.prop.1 j
  refine ⟨q • x.val^j, (A.reg.restrictScalars ℚ).smul_mem hxj q, ?_, i, ?_⟩
  · rw [spectral_smul _ hxj, norm_inc]
    rw [le_div_iff₀ (by positivity)] at hq
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (v.abv.nonneg _)) hq
    refine spectral_le (by positivity) fun t ht => ?_
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_spectral x.prop.1 t ht) _
  · rw [test_def, smul_mul_assoc, ← pow_succ, map_smul,
      Polynomial.coeff_smul, smul_eq_mul, map_mul]
    rw [div_le_iff₀ (by positivity)] at hq'
    calc
      M ≤ v.abv q * gap v * M^(j+1) := by
        rw [pow_succ, ← mul_assoc]
        exact le_mul_of_one_le_left hx.le hq'
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left
          ((h _ hkd).trans (mul_le_mul_of_nonneg_left hi (by norm_num)))
          (mul_nonneg (v.abv.nonneg q) (zero_le_one.trans (one_lt_gap v).le))
        exact this.trans_eq (by ring)
end

section Monic
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

lemma norm_sum_lt {I : Type*} {s : Finset I} {f : I → F}
    {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  obtain rfl|hne := s.eq_empty_or_nonempty
  · simpa
  obtain ⟨i,hi,h'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact h'.trans_lt (h i hi)

lemma bound_root {R : Type*} [CommRing R] {P : R[X]} (hP : P.Monic)
    {τ : R →+* F} {x : F} (hx : P.eval₂ τ x = 0)
    (h : ∀ i < P.natDegree, ‖τ (P.coeff i)‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! hgt
  rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hP.coeff_natDegree, map_one, one_mul,
    ← eq_neg_iff_add_eq_zero] at hx
  have hlt : ‖∑ i ∈ range P.natDegree, τ (P.coeff i) * x ^ i‖ < ‖x‖ ^ P.natDegree := by
    refine norm_sum_lt (by positivity) (fun i hi => ?_)
    rw [norm_mul,norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (h i (mem_range.mp hi)))
      (pow_lt_pow_right₀ hgt (mem_range.mp hi))
  rw [hx,norm_neg,norm_pow] at hlt
  exact lt_irrefl _ hlt

end Monic

open Filter
open Real (exp log)

lemma spectral_eventually {x : A} (hx : x ∈ A.reg) :
    ∀ᶠ v in cofinite, A.spectral (inc v) x ≤ 1 := by
  obtain ⟨P,hP,hx⟩ := hx
  have hf : ∀ᶠ v : Place ℚ in cofinite, ¬v.IsInf :=
    (show {v : Place ℚ | v.IsInf}.Finite from Place.finite_base ℚ none).compl_mem_cofinite
  have hc : ∀ᶠ v : Place ℚ in cofinite,
      ∀ i < P.natDegree, ∀ j < (P.coeff i).natDegree + 1,
      v.abv ((P.coeff i).coeff j) ≤ 1 := by
    refine (eventually_all_finite (Set.finite_Iio _)).mpr fun i _ =>
      (eventually_all_finite (Set.finite_Iio _)).mpr fun j _ => ?_
    by_cases hz : (P.coeff i).coeff j = 0
    · exact .of_forall fun v => by simp [hz]
    have : ∀ᶠ v : Place ℚ in cofinite, v.abv ((P.coeff i).coeff j) = 1 :=
      Place.hasFiniteMulSupport hz
    exact this.mono fun _ h => h.le
  filter_upwards [hf,hc] with v hv hcv
  have := completedAt.isUltrametricDist hv
  refine spectral_le zero_le_one fun p hp => bound_root hP
    (τ:=p.toRingHom.comp (algebraMap _ _)) ?_ ?_
  · exact (P.hom_eval₂ _ _ _).symm.trans (by rw [hx,map_zero])
  · intro i hi
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ L.R]
    change ‖A.res p (algebraMap _ _ _)‖ ≤ _
    rw [L.sol_poly, Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j hj => ?_)
    rw [norm_mul,norm_inc,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hcv i hi _ (mem_range.mp hj))).trans (pow_le_one₀ (norm_nonneg _) hp)

lemma spectral_upper {x : A} (hx : x ∈ A.reg) :
    ∃ E, Gauge.Light E ∧ ∀ v, A.spectral (inc v) x ≤ exp (E v) := by
  refine ⟨fun v => log (max 1 (A.spectral (inc v) x)), ?_, fun v => ?_⟩
  · show ∀ᶠ v in cofinite, log (max 1 (A.spectral (inc v) x)) = 0
    exact (spectral_eventually hx).mono fun v hv => by rw [max_eq_left hv,Real.log_one]
  · rw [Real.exp_log (by positivity)]
    exact le_max_right ..

section
open Gauge hiding test

lemma g_seminorm : IsSeminorm v (g A n v) where
  nonneg x := spectral_nonneg ..
  add_le x y := spectral_add_le (inc v) x.prop.1 y.prop.1
  smul a x := by
    simp only [g, Submodule.coe_smul_of_tower]
    rw [spectral_smul _ x.prop.1, norm_inc]
    rfl
  nonarch hv x y := by
    have := completedAt.isUltrametricDist (show v.base ≠ none from hv)
    exact spectral_add_le_max (inc v) x.prop.1 y.prop.1

variable [SpectralKit]

open scoped Classical

lemma spectral_ref (A : Cover L) (v : Place ℚ) :
    A.SpectralBounds (inc v) (if v.IsInf then (A.deg:ℝ) else 1) := by
  cases v with
  | inf w =>
    rw [ite_eq_left (Place.isInf_inf w)]
    exact SpectralKit.complex A (inc (.inf w))
  | fin w =>
    rw [ite_eq_right (Place.not_isInf_fin w)]
    have := completedAt.isUltrametricDist
      (show (Place.fin w).base ≠ none from Place.not_isInf_fin w)
    exact SpectralKit.finite ..

lemma g_pos {x : A.W n} (hx : x ≠ 0) : 0 < g A n v x :=
  (spectral_ref A v).pos x.prop.1 (fun e => hx (Subtype.ext e))

lemma trace_bound {z : A} (hz : z ∈ A.reg) (v : Place ℚ) (i : ℕ) :
    v.abv ((A.tracePoly z).coeff i) ≤ exp (arch v (log (A.deg + 1))) * A.spectral (inc v) z := by
  rw [← norm_inc]
  refine ((spectral_ref A v).trace hz i).trans
    (mul_le_mul_of_nonneg_right ?_ (spectral_nonneg ..))
  simp [arch]
  split
  · rw [Real.exp_log (by positivity)]; simp
  · simp

lemma test_bound {z : A} (hz : z ∈ A.reg) (i : ℕ) (x : A.W n) :
    v.abv (test A n z i x) ≤
      exp (arch v (log (A.deg + 1))) * (A.spectral (inc v) z * g A n v x) :=
  (trace_bound (A.reg.mul_mem hz x.prop.1) _ _).trans
    (mul_le_mul_of_nonneg_left (spectral_mul_le _ hz x.prop.1) (by positivity))

lemma exact_detect_round (h : Detects A n v 1) (hv : ¬v.IsInf) (x : A.W n) :
    ∃ q, v.abv q = g A n v x := by
  obtain ⟨z,hz,hz',i,hi⟩ := h x
  rw [one_mul] at hi
  refine ⟨_, le_antisymm ((test_bound hz i x).trans ?_) hi⟩
  rw [arch_eq_zero hv,Real.exp_zero,one_mul]
  exact mul_le_of_le_one_left (g_seminorm.nonneg _) hz'

variable {ι : Type} (F : A.Frame ι)
include F

lemma span_test (n : ℕ) :
    Submodule.span ℚ {f : Module.Dual ℚ (A.W n) | ∃ z ∈ A.reg, ∃ i, test A n z i = f} = ⊤ := by
  have := F.finite_W (n := (n:ℤ))
  refine Subspace.dualCoannihilator_dualAnnihilator_eq.symm.trans ?_
  suffices h : Submodule.dualCoannihilator (Submodule.span ℚ
    {f : Module.Dual ℚ (A.W n) | ∃ z ∈ A.reg, ∃ i, test A n z i = f}) = ⊥ by
    simp [h]
  rw [eq_bot_iff]
  intro x hx
  show x = 0
  by_contra hne
  let v : Place ℚ := .inf (Classical.arbitrary _)
  obtain ⟨z,hz,_,i,hi⟩ := detects F v n x
  rw [(Submodule.mem_dualCoannihilator _).mp hx _
    (Submodule.subset_span ⟨z,hz,i,rfl⟩),map_zero,mul_zero] at hi
  exact (g_pos hne).not_ge hi

variable [Gauge.Laws (Place ℚ)]

lemma good_g (n : ℕ) : Good (g A n) where
  seminorm _ := g_seminorm
  upper x := spectral_upper x.prop.1
  lower f := by
    have hf := (span_test F n).ge (Submodule.mem_top (x:=f))
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨z,hz,i,rfl⟩ := hf
      obtain ⟨E,hE,he⟩ := spectral_upper hz
      refine ⟨_, (Laws.light_arch (log (A.deg+1))).add hE, fun v x => (test_bound hz i x).trans ?_⟩
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (he v)
        (g_seminorm.nonneg x)) (by positivity)
    | zero =>
      refine ⟨_, light_zero, fun v x => ?_⟩
      simp only [LinearMap.zero_apply,map_zero,Real.exp_zero,one_mul]
      exact g_seminorm.nonneg _
    | add f g _ _ ihf ihg =>
      obtain ⟨E,hE,he⟩ := ihf
      obtain ⟨D,hD,hd⟩ := ihg
      refine ⟨_, (Laws.light_arch (log 2)).add (hE.max hD), fun v x => ?_⟩
      have hf' := (he v x).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (le_max_left _ (D v))) (g_seminorm.nonneg _))
      have hg' := (hd v x).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (le_max_right (E v) _)) (g_seminorm.nonneg _))
      rw [LinearMap.add_apply]
      by_cases hv : IsArch v
      · rw [arch_eq hv,Real.exp_add,Real.exp_log (by norm_num),mul_assoc,two_mul]
        exact ((abv v).add_le _ _).trans (add_le_add hf' hg')
      rw [arch_eq_zero hv,zero_add]
      exact (System.nonarch v hv _ _).trans (max_le hf' hg')
    | smul a f _ ih =>
      obtain ⟨E,hE,he⟩ := ih
      refine ⟨_, (Laws.light_log a).add hE, fun v x => ?_⟩
      rw [LinearMap.smul_apply, smul_eq_mul, map_mul, Real.exp_add, mul_assoc]
      exact mul_le_mul (Real.le_exp_log _) (he v x) ((abv v).nonneg _) (by positivity)

lemma height_g_nonneg (x : A.W n) : 0 ≤ height (g A n) x := by
  by_cases hx : x = 0
  · rw [hx,(good_g F _).height_zero]
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (log (A.deg+1) / -(height (g A n) x))
  have ht (m : ℕ) (hm : N ≤ m) (i : ℕ) : (A.tracePoly (x.val^m)).coeff i = 0 := by
    by_contra hne
    have hh : 0 ≤ log (A.deg+1) + m * height (g A n) x := by
      refine (hasMean_log ((A.tracePoly (x.val^m)).coeff i)).le
        ((hasMean_arch _).add (((good_g F n).hasMean_height x).const_mul m)) (fun v => ?_)
      rw [Real.log_le_iff_le_exp ((abv v).pos hne), Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (g_pos hx)]
      refine (trace_bound (A.reg.pow_mem x.prop.1 m) v i).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine spectral_le (pow_nonneg (g_seminorm.nonneg _) _) (fun p hp => ?_)
      rw [map_pow,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_spectral x.prop.1 p hp) _
    have hh' := (div_lt_iff₀ (neg_pos.mpr h)).mp
      (hN.trans_le (Nat.cast_le.mpr hm))
    linarith
  let v : Place ℚ := .inf (Classical.arbitrary _)
  have yreg := A.reg.pow_mem x.prop.1 N
  have hy : A.spectral (inc v) (x.val^N) ≤ 0 := by
    refine ((spectral_ref A v).test yreg le_rfl).mpr fun k i => ?_
    by_cases hk : k = 0
    · subst k
      simpa using ((spectral_ref A v).test yreg (spectral_nonneg ..)).mp le_rfl 0 i
    rw [← pow_mul, ht _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)),
      map_zero,norm_zero,zero_pow hk,mul_zero]
  refine (g_pos (v:=v) hx).not_ge (spectral_le le_rfl fun p hp => ?_)
  have := (le_spectral yreg p hp).trans hy
  rw [map_pow,norm_pow] at this
  by_contra! hpos
  exact (pow_pos hpos _).not_ge this

end
end OAI.NumberTheory.Transcendence.Curves.RCost.BoundsArithmetic
