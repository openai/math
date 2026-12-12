module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Roots
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.ComplexMeasure
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.LinearForms
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum
import OAI.NumberTheory.Transcendence.Schanuel.Window.Average
import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Mahler height under radical specialization

Last piece for `EtaleSamplingExists`.

P in variables κ over K[X], coefficients pᵢ unimodular. At each
place consider averaging the local Mahler contribution for P(z),
over zⁿ=c (fixed c>1), n growing through primes.
* Infinite place: Riemann sum via continuity (specializations for
  all parameters nonzero as polynomials), limit via Fubini.
* Finite: Gauss norm ≤ full Gauss norm. Uniform lower bound via a
  dual tuple (Bézout). Most z (all but boundedly many) have distance
  at least r=|z| from the roots of a chosen pᵢ by separation. Hence
  |pᵢ(z)| is at least the norm of any term at radius r, by comparison
  with all values in the open disk, then Cauchy. And r→1.
* Global dominated convergence thanks to the dual tuple.

Credits throughout as elsewhere, including adaptation of existing
project wisdom; especially places API, dual-tuple idea as in
`OAI.NumberTheory.Transcendence.Exponential.Heights.Bound`; root comparisons as in
`OAI.NumberTheory.Transcendence.PeriodRelations.P6.Det.PriceGame.Sampling`, `Curves.Taylor.RationalGrowth`,
`OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Kindle`, `OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Project`. New/modified.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Arith MvPolynomial Real Filter
open scoped Topology BigOperators

namespace Conv

open Ringlet

variable {K κ : Type} [Field K]
variable {c : ℕ} {n : Nat.Primes}
variable {m : ℕ → Nat.Primes} (hc : 1 < c)
  (hm : Tendsto (fun i ↦ (m i : ℕ)) atTop atTop)

variable (P Q : MvPolynomial κ (MvPolynomial Unit K))

abbrev flat := (sumAlgEquiv K κ Unit).symm P

abbrev remote (w : Emb K) (z : closureAt w.base) := P.map (eval₂Hom w.hom (fun _ => z))

def value [Finite κ] (w : Emb K) (z : closureAt w.base) : ℝ :=
  localMa (remote P w z) ⟨w.base, RingHom.id _⟩

def mean [Finite κ] (w : Emb K) (c : ℕ) (n : Nat.Primes) : ℝ :=
  𝔼 z : Ringlet (closureAt w.base) c n, value P w z.val

/-! ## Unimodularity -/

def Dual : Prop := ∃ s : Finset (κ →₀ ℕ), ∑ d ∈ s, Q.coeff d * P.coeff d = 1

lemma has_dual (h : Unimod P) : ∃ Q, Dual P Q := by
  obtain ⟨q,hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((Ideal.eq_top_iff_one _).mp h)
  exact ⟨AddMonoidAlgebra.ofCoeff q, q.support, hq⟩

variable {P Q} (h : Dual P Q)
include h

lemma Dual.remote (w : Emb K) (z : closureAt w.base) :
    ∃ s : Finset (κ →₀ ℕ), ∑ d ∈ s, (remote Q w z).coeff d * (remote P w z).coeff d = 1 := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s, ?_⟩
  simp only [Conv.remote, coeff_map, ← map_mul, ← map_sum, hs, map_one]

lemma Dual.coeff_ne (w : Emb K) (z : closureAt w.base) :
    (fun d => (Conv.remote P w z).coeff d) ≠ 0 := by
  obtain ⟨s,hs⟩ := h.remote w z
  intro e
  have hz d : (Conv.remote P w z).coeff d = 0 := congrFun e d
  simp [hz] at hs

lemma flat_coeff_ne : (fun d => (flat P).coeff d) ≠ 0 := by
  intro e
  have hz : flat P = 0 :=
    MvPolynomial.ext _ _ fun d => congrFun e d
  have : P = 0 := (map_eq_zero_iff _ (AlgEquiv.injective _)).mp hz
  obtain ⟨s,hs⟩ := h
  simp [this] at hs

omit h
variable [Finite κ]

/-! ## Finite places: basic bounds -/

abbrev onePoly (P : MvPolynomial κ (MvPolynomial Unit K)) (d : κ →₀ ℕ) :=
  uniqueAlgEquiv K Unit (P.coeff d)

omit [Finite κ] in
lemma remote_coeff (w : Emb K) (z : closureAt w.base) (d : κ →₀ ℕ) :
    (remote P w z).coeff d = (onePoly P d).eval₂ w.hom z := by
  change AddMonoidAlgebra.coeff (P.map (eval₂Hom w.hom fun _ => z)) d = _
  rw [coeff_map, onePoly, eval₂_const_uniqueAlgEquiv]
  rfl

section
variable (w : Emb K) (hw : w.base ≠ none)
include hw

lemma coeff_value_le (P : MvPolynomial κ (MvPolynomial Unit K))
    (z : closureAt w.base) (d : κ →₀ ℕ) :
    ‖(remote P w z).coeff d‖ ≤ exp (value P w z) := by
  rw [value, localMa_finite _ (by exact hw)]
  exact Emb.abv_le_exp_logs ⟨w.base, RingHom.id _⟩ (finiteRange_mvCoeff (remote P w z)) d

lemma coeff_generic_le (P : MvPolynomial κ (MvPolynomial Unit K)) {z : closureAt w.base}
    (hz : ‖z‖ ≤ 1) (d : κ →₀ ℕ) :
    ‖(remote P w z).coeff d‖ ≤ exp (localMa (flat P) w) := by
  have := closureAt.isUltrametricDist hw
  rw [remote_coeff, localMa_finite _ hw]
  refine Gauss.norm_eval_le hz _ (fun i => ?_)
  rw [coeff_uniqueAlgEquiv]
  change ‖w.hom (coeff (Finsupp.single default i) (coeff d P))‖ ≤ _
  rw [← coeff_sumAlgEquiv_symm]
  exact w.abv_le_exp_logs (finiteRange_mvCoeff _) _

include h

lemma bounds {z : closureAt w.base} (hz : ‖z‖ ≤ 1) :
    value P w z ∈ Set.Icc (-(localMa (flat Q) w)) (localMa (flat P) w) := by
  constructor
  · have := closureAt.isUltrametricDist hw
    obtain ⟨s,hs⟩ := h.remote w z
    rw [neg_le_iff_add_nonneg, ← one_le_exp_iff]
    calc
      _ = ‖∑ d ∈ s, (remote Q w z).coeff d * (remote P w z).coeff d‖ := by rw [hs, norm_one]
      _ ≤ _ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun d _ => by
        rw [norm_mul, add_comm, exp_add]
        exact mul_le_mul (coeff_generic_le w hw Q hz d) (coeff_value_le w hw P z d)
          (norm_nonneg _) (exp_pos _).le
  · rw [value, localMa_finite _ (by exact hw)]
    exact Emb.logs_le _ (h.coeff_ne w z) (coeff_generic_le w hw P hz)

lemma attained :
    ∃ (d : κ →₀ ℕ) (k : ℕ),
      ‖w.hom ((onePoly P d).coeff k)‖ = exp (localMa (flat P) w) := by
  rw [localMa_finite _ hw, Emb.logs]
  have fin := finiteRange_map (finiteRange_mvCoeff (flat P)) w.abv
  obtain ⟨e,he⟩ := fin.isCompact.sSup_mem (Set.range_nonempty _)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (flat_coeff_ne h)
  rw [exp_log ((w.abv.pos hi).trans_le (le_ciSup fin.bddAbove i))]
  induction e using Finsupp.induction_sumElim with
  | sumElim d j =>
    refine ⟨d,j default, ?_⟩
    rw [onePoly, ← coeff_uniqueAlgEquiv_symm _ _ j, AlgEquiv.symm_apply_apply]
    change ‖w.hom (coeff j (coeff d P))‖ = _
    rw [← coeff_sumAlgEquiv_symm]
    exact he

end

/-! ## Finite places: convergence -/

include hc in
lemma nonempty_ringlet [IsAlgClosed K] [CharZero K] : Nonempty (Ringlet K c n) :=
  Fintype.card_pos_iff.mp (by rw [card hc]; exact n.2.pos)

lemma radius_le (F : Type) [NormedField F] [IsUltrametricDist F] : radius F c n ≤ 1 :=
  rpow_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _) (by positivity)

include hc hm in
attribute [local instance] primes_fact in
lemma separation (b : Option Nat.Primes) (hb : b ≠ none) :
    ∀ᶠ i in atTop, ∀ x y : Ringlet (closureAt b) c (m i),
      dist x.val y.val < radius (closureAt b) c (m i) → x = y := by
  cases b with
  | none => contradiction
  | some p =>
    filter_upwards [hm.eventually (eventually_gt_atTop p.val)] with i hi x y h
    have hn : ¬ p.val ∣ (m i).val :=
      fun e => hi.ne ((Nat.prime_dvd_prime_iff_eq p.2 (m i).2).mp e)
    have hy : 0 < ‖y.val‖ := by rw [norm_eq_radius]; exact radius_pos hc
    have hy' := norm_pos_iff.mp hy
    apply Subtype.ext
    apply (div_eq_one_iff_eq hy').mp
    refine Local.eq_of_pow_eq_one hn ?_ (one_pow _) ?_
    · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy'), x.property, y.property]
    · rw [div_sub_one hy', norm_div, div_lt_one hy, ← dist_eq_norm, norm_eq_radius]
      exact h

open Curves.DiskEstimates in
lemma root_free {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    (p : Polynomial F) {r : ℝ} (hr : 0 < r) {z : F} (hz : ‖z‖ ≤ r)
    (h : ∀ a ∈ p.roots, r ≤ dist z a) (k : ℕ) :
    ‖p.coeff k‖ * r ^ k ≤ ‖p.eval z‖ := by
  refine norm_coeff_mul_pow_le (ultra_averaging F) p hr ?_ k
  intro t ht
  have s := IsAlgClosed.splits p
  rw [s.eval_eq_prod_roots t, s.eval_eq_prod_roots z, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change normHom (_ : F) ≤ normHom (_ : F)
  rw [← Multiset.prod_hom', ← Multiset.prod_hom']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun a _ => norm_nonneg (t-a)) ?_
  intro a ha
  change ‖t - a‖ ≤ ‖z - a‖
  rw [← dist_eq_norm, ← dist_eq_norm]
  have : dist t z ≤ r :=
    (dist_triangle_max t 0 z).trans (max_le (by simpa using ht.le) (by simpa using hz))
  exact (dist_triangle_max t z a).trans (max_le (this.trans (h a ha)) le_rfl)

lemma except_lower {F α : Type} [PseudoMetricSpace F] [IsUltrametricDist F]
    [Fintype α] [Nonempty α] {r : ℝ} (s : Finset F) (z : α → F)
    (sep : ∀ i j, dist (z i) (z j) < r → i = j)
    (f : α → ℝ) {L B : ℝ} (hb : 0 ≤ B) (h : ∀ i, L - B ≤ f i)
    (good : ∀ i, (∀ a ∈ s, r ≤ dist (z i) a) → L ≤ f i) :
    L - s.card * B / Fintype.card α ≤ 𝔼 i, f i := by
  classical
  choose k _ hk using fun a => Finset.exists_min_image _ (fun i => dist (z i) a)
    Finset.univ_nonempty
  let bad := s.image k
  calc
    _ ≤ 𝔼 i : α, (L - if i ∈ bad then B else 0) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact Finset.card_image_le
    _ ≤ _ := by
      refine Finset.expect_le_expect fun i _ => ?_
      split
      · exact h _
      · rename_i hi
        rw [sub_zero]
        refine good i (fun a ha => le_of_not_gt fun hia => hi ?_)
        refine Finset.mem_image.mpr ⟨a,ha,sep _ _ ((dist_triangle_max _ a _).trans_lt ?_)⟩
        rw [dist_comm a (z i)]
        exact max_lt ((hk a i (Finset.mem_univ _)).trans_lt hia) hia

section
variable (w : Emb K) (hw : w.base ≠ none)
include h hc hw

lemma mean_bounds :
    mean P w c n ∈ Set.Icc (-(localMa (flat Q) w)) (localMa (flat P) w) := by
  have := closureAt.isUltrametricDist hw
  have : Nonempty (Ringlet (closureAt w.base) c n) := nonempty_ringlet hc
  have b := fun z : Ringlet (closureAt w.base) c n =>
    bounds h w hw ((norm_eq_radius z).le.trans (radius_le _))
  exact ⟨Finset.le_expect Finset.univ_nonempty (fun z _ => (b z).1),
    Finset.expect_le Finset.univ_nonempty (fun z _ => (b z).2)⟩

include hm

lemma tendsto_mean_finite :
    Tendsto (fun i => mean P w c (m i)) atTop (𝓝 (localMa (flat P) w)) := by
  classical
  have := closureAt.isUltrametricDist hw
  let A := localMa (flat P) w
  let B := |A + localMa (flat Q) w|
  obtain ⟨d,k,hk⟩ := attained h w hw
  let p := (onePoly P d).map w.hom
  let s := p.roots.toFinset
  let r (i : ℕ) := radius (closureAt w.base) c (m i)
  -- Estimate from the coefficient attaining the generic norm: cost at
  -- most -k * log r, except a bounded number of samples that might be
  -- too close to roots and instead cost at most B each by Bézout.
  have low : Tendsto (fun i => A + k * log (r i) - s.card * B / (m i).val) atTop (𝓝 A) := by
    have hr : Tendsto r atTop (𝓝 1) := tendsto_radius hc hm
    simpa using ((((hr.log one_ne_zero).const_mul (k : ℝ)).const_add A).sub
      (tendsto_const_nhds.div_atTop (a := s.card * B) (tendsto_natCast_atTop_atTop.comp hm)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_
    (.of_forall fun i => (mean_bounds hc h w hw).2)
  filter_upwards [separation hc hm _ hw] with i sep
  have : Nonempty (Ringlet (closureAt w.base) c (m i)) := nonempty_ringlet hc
  have rp : 0 < r i := radius_pos hc
  have rle : r i ≤ 1 := radius_le _
  rw [← card (K := closureAt w.base) hc]
  refine except_lower s Subtype.val sep _ (abs_nonneg _) (fun z => ?_) ?_
  · have b := (bounds h w hw ((norm_eq_radius z).le.trans rle)).1
    linarith only [b, le_abs_self (A + localMa (flat Q) w),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (log_nonpos rp.le rle)]
  · intro z hz
    rw [← exp_le_exp, exp_add, exp_nat_mul, exp_log rp]
    calc
      _ = ‖p.coeff k‖ * r i ^ k := by rw [Polynomial.coeff_map, hk]
      _ ≤ ‖p.eval z.val‖ :=
        root_free _ rp (norm_eq_radius z).le (fun a ha => hz a (Multiset.mem_toFinset.mpr ha)) k
      _ ≤ _ := by
        rw [Polynomial.eval_map, ← remote_coeff]
        exact coeff_value_le w hw P z.val d

end

/-! ## Infinite places -/

section
open MeasureTheory OAI.NumberTheory.Transcendence.Schanuel

include hc in
lemma spin (f : C(ℂ, ℝ)) :
    (𝔼 z : Ringlet ℂ c n, f z.val) =
      𝔼 j : Fin n.val, f (radius ℂ c n * (Window.sample j : ℂ)) := by
  let r := radius ℂ c n
  have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos hc).ne'
  have rp : r ^ n.val = c := by
    dsimp only [r]
    rw [radius, rpow_inv_natCast_pow (norm_nonneg _) n.2.ne_zero, Complex.norm_natCast]
  let z (j : Fin n.val) : Ringlet ℂ c n := ⟨(r : ℂ) * Window.sample j, by
    rw [mul_pow, Window.coe_sample_pow, mul_one]; exact_mod_cast rp⟩
  refine (Fintype.expect_bijective z ?_ _ _ (fun _ => rfl)).symm
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, card hc]
  exact ⟨fun _ _ h => Window.sample_injective
    (Subtype.ext (mul_left_cancel₀ r0 (congrArg Subtype.val h))), rfl⟩

include hc hm in
lemma riemann (f : C(ℂ, ℝ)) :
    Tendsto (fun i => 𝔼 z : Ringlet ℂ c (m i), f z.val) atTop
      (𝓝 (∫ t : UnitAddCircle, f t.toCircle)) := by
  let g : C(ℝ, C(Circle, ℝ)) :=
    ContinuousMap.curry ⟨fun x => f (x.1 * (x.2 : ℂ)), by fun_prop⟩
  have e : (g 1 : Circle → ℝ) = fun z : Circle => f z := by
    funext z
    change f ((1 : ℝ) * (z : ℂ)) = _
    simp
  rw [integral_phase_eq_average, OAI.Analysis.Harmonic.avg_eq_integral_one, ← e]
  have t := (Window.sample_mean (g 1).continuous).comp hm
  apply t.congr_dist
  have r := (g.continuous.tendsto _).comp (tendsto_radius (F := ℂ) hc hm)
  have d := tendsto_const_nhds.dist (a := g 1) r
  rw [dist_self] at d
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) d
  have : NeZero (m i).val := ⟨(m i).2.ne_zero⟩
  have e₁ := Fintype.expect_eq_sum_div_card (fun j : Fin (m i).val => g 1 (Window.sample j))
  rw [Fintype.card_fin] at e₁
  rw [Function.comp_apply, ← e₁, spin hc, Real.dist_eq, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty
    (fun j _ => ContinuousMap.dist_apply_le_dist (f := g 1) (g := g (radius ℂ c (m i)))
      (Window.sample j)))

variable (σ : K →+* ℂ)

lemma value_eq_arch (z : ℂ) :
    value P ⟨none, σ⟩ z = arch (remote P ⟨none, σ⟩ z) := by
  rw [value, localMa_arch, MvPolynomial.map_id]

include h in
lemma continuous_value : Continuous (value P ⟨none, σ⟩ : ℂ → ℝ) := by
  simp_rw [show (value P ⟨none, σ⟩ : ℂ → ℝ) = _ from funext (value_eq_arch σ)]
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨s,hs,hz⟩ := exists_compact_mem_nhds z
  have := isCompact_iff_compactSpace.mp hs
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.mpr ?_) hz
  let w : Emb K := ⟨none, σ⟩
  refine continuous_arch P.support (fun t : s => remote P w t.val) ?_
    (fun _ => support_map_subset ..) ?_
  · have h' : Continuous (fun x : s × (κ → ℂ) =>
          eval (Sum.elim x.2 (fun _ => x.1.val)) ((flat P).map σ)) := by
      refine (continuous_eval _).comp (continuous_pi (fun i => ?_))
      cases i <;> simp <;> fun_prop
    refine h'.congr (fun x => ?_)
    rw [eval_map, remote, eval_map]
    exact ((eval₂Hom_sumAlgEquiv (flat P) σ x.2 (fun _ => x.1.val)).symm.trans (by
      rw [flat, AlgEquiv.apply_symm_apply]; rfl))
  · intro t e
    apply h.coeff_ne w t.val
    rw [e]
    rfl

include h hc hm in
lemma tendsto_mean_arch [ArchMahlerLaws] :
    Tendsto (fun i => mean P ⟨none, σ⟩ c (m i)) atTop
      (𝓝 (localMa (flat P) ⟨none, σ⟩)) := by
  have he : (∫ t : UnitAddCircle, value P ⟨none, σ⟩ (t.toCircle : ℂ)) =
      localMa (flat P) ⟨none, σ⟩ := by
    rw [← (volume_preserving_piUnique (fun _ : Unit => UnitAddCircle)).integral_comp',
      localMa_arch, ← (sumAlgEquiv ℂ κ Unit).symm_apply_apply ((flat P).map σ),
      sumAlgEquiv_map, flat, AlgEquiv.apply_symm_apply, ← ArchMahlerLaws.integral_arch]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [value_eq_arch, remote, MvPolynomial.map_map]
    refine congrArg arch (congrArg (fun g => P.map g) (RingHom.ext (fun p => ?_)))
    rw [RingHom.comp_apply, eval_map]
    rfl
  rw [← he]
  exact riemann hc hm ⟨_, continuous_value h σ⟩

end

/-! ## Global -/

-- As in PreimageBounds.Ma change of field.
lemma local_id (p : MvPolynomial κ K) (b : Option Nat.Primes) (σ : K →+* closureAt b) :
    localMa p ⟨b, σ⟩ = localMa (p.map σ) ⟨b, RingHom.id _⟩ := by
  cases b
  · rw [localMa_arch, localMa_arch, MvPolynomial.map_id]
  · rw [localMa_finite _ (by simp), localMa_finite _ (by simp)]
    simp_rw [Emb.logs, coeff_map]
    rfl

variable [NumberField K]

abbrev term (p : MvPolynomial κ K) (b : Option Nat.Primes) : ℝ :=
  Emb.contribution b (localMa p)

lemma term_sum (p : MvPolynomial κ K) : HasSum (term p) (ma p) := by
  rw [ma_eq_mean]
  exact (light_localMa p).hasSum

lemma term_eq {v : SingleAlgebraicSample K} (hv : Radical v c n) (b : Option Nat.Primes) :
    term (P.map v.ev) b = 𝔼 σ : K →+* closureAt b, mean P ⟨b,σ⟩ c n := by
  rw [term, Emb.contribution_apply, Emb.localMean_eq_expect]
  change _ = 𝔼 σ : K →+* closureAt b, 𝔼 z : Ringlet (closureAt b) c n, value P ⟨b,σ⟩ z.val
  rw [← Finset.expect_product', Finset.univ_product_univ]
  refine Fintype.expect_bijective _ (hv.bijective _) _ _ (fun τ => ?_)
  rw [local_id, MvPolynomial.map_map]
  have e : τ.comp v.ev =
      eval₂Hom (τ.comp (algebraMap K v.L)) (fun _ => τ v.z) := by
    apply ringHom_ext <;> simp [SingleAlgebraicSample.ev]
  rw [e]
  rfl

include h hc hm

-- At each rational place average over embeddings of K into closureAt.
-- Under the radical extension each embedding pairs independently with
-- every possible root — hence term_eq. So termwise convergence; now
-- dominated convergence (dominate at finite places via mean_bounds).

lemma global [ArchMahlerLaws] (v : ℕ → SingleAlgebraicSample K) (hv : ∀ i, Radical (v i) c (m i)) :
    Tendsto (fun i => ma (P.map (v i).ev)) atTop (𝓝 (ma (flat P))) := by
  classical
  have each (b) :
      Tendsto (fun i => term (P.map (v i).ev) b) atTop (𝓝 (term (flat P) b)) := by
    simp_rw [term_eq (hv _), term, Emb.contribution_apply, Emb.localMean_eq_expect,
      Fintype.expect_eq_sum_div_card]
    refine (tendsto_finsetSum _ (fun σ _ => ?_)).div_const _
    cases b with
    | none => exact tendsto_mean_arch hc hm h σ
    | some p => exact tendsto_mean_finite hc hm h _ (by simp)
  obtain ⟨A,hA⟩ := (each none).norm.bddAbove_range
  have sum := ((term_sum (flat P)).summable.abs.add
    (term_sum (flat Q)).summable.abs).update none A
  simp_rw [← (term_sum _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence sum each (.of_forall (fun i b => ?_))
  by_cases hb : b = none
  · subst b
    rw [Function.update_self]
    exact hA ⟨i,rfl⟩
  rw [Function.update_of_ne hb, Real.norm_eq_abs, abs_le, term_eq (hv i)]
  have bd := fun σ => mean_bounds hc h (n := m i) ⟨b,σ⟩ hb
  constructor
  · refine le_trans (b := -term (flat Q) b) (neg_le_neg
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))) ?_
    rw [term, Emb.contribution_apply, Emb.localMean_eq_expect, ← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun σ _ => (bd σ).1
  · refine le_trans (b := term (flat P) b) ?_
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    rw [term, Emb.contribution_apply, Emb.localMean_eq_expect]
    exact Finset.expect_le_expect fun σ _ => (bd σ).2

end Conv

public theorem RadicalLimit.of_prerequisites [ArchMahlerLaws] : RadicalLimit := by
  intro K _ _ c hc m hm v hv κ _ P h
  obtain ⟨Q,hQ⟩ := Conv.has_dual P h
  exact Conv.global hc hm hQ v hv

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
