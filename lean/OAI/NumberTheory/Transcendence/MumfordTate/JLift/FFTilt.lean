module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel
import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Tilt of Cp

The fraction field of the integral tilt, valuation, completeness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O

variable (p) in
lemma primeFacts : p.Prime ∧ 1 < (p : ℝ) ∧ 0 < (p : ℝ) ∧ (p : ℝ)⁻¹ < 1 := by
  have hp : p.Prime := Fact.out
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨hp,h,zero_lt_one.trans h,inv_lt_one_of_one_lt₀ h⟩

variable (p) in
lemma norm_p_O : ‖(p : O)‖ = (p : ℝ)⁻¹ := norm_p p ℂ_[p]

scoped instance : Fact ¬ IsUnit (p : O) := ⟨by
  rw [isUnit_iff_norm,norm_p_O]; exact (primeFacts p).2.2.2.ne⟩

variable (p) in
lemma teich_zero : Ainf.teich (0 : T) = 0 := by
  apply (Ainf.whole p O).eq
  intro n
  rw [sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (p : B) ∣ Ainf.teich (0 : T) := Ainf.red_zero.mp (Ainf.red_teich _)
    simpa only [pow_succ, ← map_mul, mul_zero] using mul_dvd_mul ih h

/-- Sharp on integral tilt, via Fontaine's θ. -/
def sharp : T →*₀ O where
  __ := (Ainf.full (PA.whole_int p ℂ_[p])).toMonoidHom.comp Ainf.teich
  map_zero' := by change Ainf.full _ (Ainf.teich 0) = _; rw [teich_zero,map_zero]

lemma sharp_eq (x : T) :
    sharp x = Ainf.full (PA.whole_int p ℂ_[p]) (Ainf.teich x) := by rfl

lemma sharp_at (k) (x : T) : Red.of p O (sharp (Tilt.shift k x)) = Tilt.atN k x := by
  rw [sharp_eq,Ainf.mod_full,Ainf.red_teich,Tilt.at_shift,add_zero]

lemma sharp_tilt (a : ℕ → O) (ha : ∀ n, a (n+1)^p = a n) (k) :
    sharp (Tilt.shift k (Tilt.tilt a ha)) = a k :=
  Ainf.root_unique (PA.whole_int p ℂ_[p])
    (fun n => sharp (Tilt.shift n (Tilt.tilt a ha))) a
    (fun n => by rw [← map_pow,Tilt.shift_succ_pow]) ha
    (fun n => by rw [sharp_at,Tilt.at_tilt]) _

lemma sharp_surjective : Function.Surjective (sharp (p:=p)) := by
  have hp : p.Prime := Fact.out
  have pow : ∀ a : O, ∃ b : O, b ^ p = a := by
    intro a
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) hp.pos
    exact ⟨⟨y, (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.ne_zero).mp (by
      rw [← norm_pow,hy]; exact a.prop)⟩, Subtype.ext hy⟩
  choose f hf using pow
  intro a
  let x n := f^[n] a
  have hx (n) : x (n+1)^p = x n := by unfold x; rw [Function.iterate_succ_apply',hf]
  exact ⟨Tilt.shift 0 (Tilt.tilt x hx), sharp_tilt x hx 0⟩

lemma sharp_pow (k) (x : T) : sharp (Tilt.shift k x) ^ (p^k) = sharp x := by
  induction k with
  | zero => simp [Tilt.shift_zero]
  | succ k ih => rwa [pow_succ',pow_mul,← map_pow,Tilt.shift_succ_pow]

lemma sharp_zero {x : T} : sharp x = 0 ↔ x = 0 := by
  refine ⟨fun h => Tilt.ext fun k => ?_, by rintro rfl; rw [map_zero]⟩
  have hk : sharp (Tilt.shift k x) = 0 := by
    by_contra he; exact pow_ne_zero (p^k) he ((sharp_pow k x).trans h)
  rw [← sharp_at,hk,map_zero,map_zero]

scoped instance : IsDomain T :=
  letI : Nontrivial T := sharp_surjective.nontrivial
  letI : NoZeroDivisors T := ⟨fun {x y} => by simp only [← sharp_zero, map_mul, mul_eq_zero]; exact id⟩
  NoZeroDivisors.to_isDomain _

lemma dvd_sharp {x y : T} : y ∣ x ↔ ‖sharp x‖ ≤ ‖sharp y‖ := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)
  · intro h
    by_cases hy : sharp y = 0
    · rw [hy,norm_zero,norm_le_zero_iff,sharp_zero] at h; exact h ▸ dvd_zero _
    have hp : p.Prime := Fact.out
    have ne k : sharp (Tilt.shift k y) ≠ 0 := fun he => hy (by
      rw [← sharp_pow k y, he, zero_pow (pow_ne_zero _ hp.ne_zero)])
    have div k : sharp (Tilt.shift k y) ∣ sharp (Tilt.shift k x) := by
      rwa [dvd_iff_norm_le, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
        (pow_ne_zero k hp.ne_zero), ← norm_pow, ← norm_pow, sharp_pow, sharp_pow]
    choose z hz using div
    have step k (a : T) : sharp (Tilt.shift (k+1) a)^p = sharp (Tilt.shift k a) := by
      rw [← map_pow,Tilt.shift_succ_pow]
    have zp k : z (k+1)^p = z k := by
      apply mul_left_cancel₀ (ne k)
      rw [← hz, ← step, ← mul_pow, ← hz, step]
    refine ⟨Tilt.tilt z zp, Tilt.ext fun k => ?_⟩
    rw [map_mul,Tilt.at_tilt,← sharp_at,← sharp_at k y,hz,map_mul]

lemma ultra_sharp : IsNonarchimedean (fun x : T => ‖sharp x‖) := by
  intro x y
  rcases le_total ‖sharp x‖ ‖sharp y‖ with h|h
  · exact (dvd_sharp.mp (dvd_add (dvd_sharp.mpr h) dvd_rfl)).trans (le_max_right _ _)
  · exact (dvd_sharp.mp (dvd_add dvd_rfl (dvd_sharp.mpr h))).trans (le_max_left _ _)

private def absTilt : AbsoluteValue T ℝ where
  toFun x := ‖sharp x‖
  nonneg' x := norm_nonneg _
  eq_zero' x := norm_eq_zero.trans sharp_zero
  map_mul' x y := by rw [map_mul,norm_mul]
  add_le' x y := (ultra_sharp x y).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

variable (p) in
/-- Fraction field of the tilt of Cp. -/
def Flat := FractionRing T


local notation "F" => Flat p

namespace Flat

@[no_expose] instance : NormedField F :=
  (Gauss.fracAbs (absTilt (p:=p)) ultra_sharp (FractionRing T)).toNormedField

@[no_expose] instance : Algebra T F := inferInstanceAs (Algebra T (FractionRing T))
instance : IsFractionRing T F := inferInstanceAs (IsFractionRing T (FractionRing T))
instance : CharP F p := IsFractionRing.charP T p
instance : IsUltrametricDist F :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Gauss.nonarch_fracAbs (absTilt (p:=p)) ultra_sharp (FractionRing T))

end Flat

abbrev emb : T →+* F := algebraMap _ _

lemma emb_inj : Function.Injective (emb (p:=p)) := IsFractionRing.injective _ _

lemma norm_emb_sharp (x : T) : ‖emb x‖ = ‖sharp x‖ :=
  Gauss.fracAbs_algebraMap (absTilt (p:=p)) ultra_sharp (FractionRing T) x

lemma norm_emb (x : T) : ‖emb x‖ ≤ 1 := by rw [norm_emb_sharp]; exact norm_le_one _

lemma dvd_emb {x y : T} : y ∣ x ↔ ‖emb x‖ ≤ ‖emb y‖ := by
  rw [norm_emb_sharp,norm_emb_sharp,dvd_sharp]

lemma integral {x : F} (hx : ‖x‖ ≤ 1) : ∃ a, emb a = x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective T x
  have hn := (map_ne_zero_iff emb emb_inj).mpr (nonZeroDivisors.ne_zero hb)
  rw [norm_div, div_le_one (norm_pos_iff.mpr hn), ← dvd_emb] at hx
  obtain ⟨c,rfl⟩ := hx
  exact ⟨c, by rw [eq_div_iff hn,map_mul,mul_comm]⟩

variable (p) in
def piT : T := (sharp_surjective (p : O)).choose

lemma sharp_piT : sharp (piT p) = (p : O) := (sharp_surjective (p : O)).choose_spec

lemma norm_piT : ‖emb (piT p)‖ = (p : ℝ)⁻¹ := by rw [norm_emb_sharp, sharp_piT,norm_p_O]

instance : NontriviallyNormedField F where
  non_trivial := ⟨(emb (piT p))⁻¹, by rw [norm_inv,norm_piT,inv_inv]; exact (primeFacts p).2.1⟩

lemma atN_zero {k} {a : T} :
    Tilt.atN k a = 0 ↔ ‖emb a‖ ≤ (p : ℝ)⁻¹ ^ (p^k) := by
  rw [← sharp_at, Red.zero,dvd_iff_norm_le,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero k (primeFacts p).1.ne_zero),
    ← norm_pow,sharp_pow, norm_emb_sharp, norm_p_O]

lemma atN_eq {k} {a b : T} :
    Tilt.atN k a = Tilt.atN k b ↔ dist (emb a) (emb b) ≤ (p : ℝ)⁻¹ ^ (p^k) := by
  rw [← sub_eq_zero, ← map_sub, atN_zero, map_sub, dist_eq_norm]

variable (p) in
lemma exists_level {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, (p : ℝ)⁻¹ ^ (p^k) < ε :=
  let h := primeFacts p
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h.2.2.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt h.1.one_lt) |>.eventually (gt_mem_nhds hε)).exists

instance : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N,hN⟩ := hu 1 zero_lt_one
  have lifts n : ∃ a, N ≤ n → emb a = u n - u N := by
    by_cases hn : N ≤ n
    · obtain ⟨a,ha⟩ := integral (by rw [← dist_eq_norm]; exact (hN n hn N le_rfl).le)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose a ha using lifts
  have stable (k) : ∃ z, ∀ᶠ n in atTop, Tilt.atN k (a n) = z := by
    have hp := (primeFacts p).2.2.1
    obtain ⟨M,hM⟩ := hu ((p : ℝ)⁻¹ ^ (p^k)) (by positivity)
    refine ⟨Tilt.atN k (a (max M N)), ?_⟩
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N] with n hm hn
    rw [atN_eq, ha n hn, ha _ (le_max_right ..), dist_sub_right]
    exact (hM n hm _ (le_max_left ..)).le
  choose z hz using stable
  have step (k) : z (k+1)^p = z k := by
    obtain ⟨n,h,h'⟩ := ((hz (k+1)).and (hz k)).exists
    rw [← h, Tilt.rule, h']
  refine ⟨emb (Tilt.seq z step) + u N, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := exists_level p hε
  filter_upwards [hz k, eventually_ge_atTop N] with n hz hn
  rw [← dist_sub_right _ _ (u N), add_sub_cancel_right, ← ha n hn]
  exact lt_of_le_of_lt (atN_eq.mp (by rw [Tilt.at_seq,hz])) hk

/-! ### Integral Galois orbits -/

def actTilt (g : GQp p) : T →+* T := Tilt.map p (galInt g)

lemma sharp_actTilt (g : GQp p) (a) : sharp (actTilt g a) = g • sharp a := by
  rw [actTilt,sharp_eq,sharp_eq, ← Ainf.map_teich, Ainf.full_map _ (PA.whole_int p ℂ_[p]),galInt_apply]

lemma norm_actTilt (g : GQp p) (a) : ‖emb (actTilt g a)‖ = ‖emb a‖ := by
  rw [norm_emb_sharp, sharp_actTilt,norm_emb_sharp]
  simp

lemma continuous_actTilt (a : T) : Continuous fun g => emb (actTilt g a) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_level p hε
  have hp := (primeFacts p).2.2.1
  have hc : ContinuousAt (fun g => g • sharp (Tilt.shift k a)) g := by fun_prop
  filter_upwards [Metric.tendsto_nhds.mp hc (p : ℝ)⁻¹ (by positivity)] with g' he
  refine lt_of_le_of_lt (atN_eq.mp ?_) hk
  rw [← sharp_at,← sharp_at]
  rw [actTilt,actTilt,Tilt.shift_map,Tilt.shift_map, ← actTilt,← actTilt,sharp_actTilt,sharp_actTilt,
    Red.eql,dvd_iff_norm_le,norm_p_O, ← dist_eq_norm]
  exact he.le

lemma actTilt_eq (g : GQp p) : actTilt g = Tilt.map p (galInt g) := by rfl

/-! ### Algebraic closedness -/

open Polynomial

lemma root_of_approx {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {f : K[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x, ‖f.eval x‖ ≤ ε) : ∃ x, f.eval x = 0 := by
  let L := AlgebraicClosure K
  let := spectralNorm.normedField K L
  let := spectralNorm.normedAlgebra K L
  have hm := hf.map (algebraMap K L)
  have hd' : 0 < (f.map (algebraMap K L)).natDegree := by rwa [hf.natDegree_map]
  by_contra! hno
  have hs : IsCompact {x | (f.map (algebraMap K L)).eval x = 0} :=
    (finite_setOfPred_isRoot hm.ne_zero).isCompact
  obtain ⟨ε,hε,hsub⟩ := hs.exists_cthickening_subset_open
    (algebraMap_isometry K L).isClosedEmbedding.isClosed_range.isOpen_compl
    (by
      rintro _ he ⟨x,rfl⟩
      exact hno x (by simpa only [Set.mem_ofPred_eq,eval_map_apply,map_eq_zero] using he))
  obtain ⟨x,hx⟩ := h _ (pow_pos hε f.natDegree)
  obtain ⟨y,hy,he⟩ := exists_root_norm_sub_le (IsAlgClosed.splits _) hd' (x := algebraMap K L x)
    hε.le (by rwa [eval_map_apply,norm_algebraMap',hm.leadingCoeff,norm_one,one_mul,hf.natDegree_map])
  exact hsub (Metric.mem_cthickening_of_dist_le _ y _ _ hy (by rwa [dist_eq_norm]))
    (Set.mem_range_self x)

lemma surjective_atN (k : ℕ) : Function.Surjective (Tilt.atN k : T →+* Red p O) := by
  induction k with
  | zero => exact FontaineBase.tilt_surj
  | succ k ih =>
    intro x
    obtain ⟨y,rfl⟩ := ih x
    exact ⟨y^p, by rw [map_pow,Tilt.rule]⟩

scoped instance : Nontrivial (Red p O) :=
  ⟨⟨1,0,fun h => Fact.out (p:= ¬ IsUnit (p : O)) (isUnit_of_dvd_one (Red.zero.mp (by rwa [map_one])))⟩⟩

lemma root_integral {f : Polynomial T} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ x, (f.map emb).eval x = 0 := by
  refine root_of_approx (hf.map _) (by rwa [hf.natDegree_map]) fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_level p hε
  let g := f.map (Tilt.atN k)
  have hs : g.Splits := by
    obtain ⟨v,hv,-,hm⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ (Red.surj p O) g) (hf.map _)
    rw [← hv]
    exact (splits_of_monic hm).map _
  obtain ⟨y,hy⟩ := hs.exists_eval_eq_zero
    (by unfold g; rw [hf.degree_map]; exact (natDegree_pos_iff_degree_pos.mp hd).ne')
  obtain ⟨a,rfl⟩ := surjective_atN k y
  exact ⟨emb a, by
    rw [eval_map_apply]
    exact (atN_zero.mp (by rw [← eval_map_apply]; exact hy)).trans hk.le⟩

instance : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  let s := IsLocalization.commonDenom (nonZeroDivisors T) f.support f.coeff
  have hs := (map_ne_zero_iff emb emb_inj).mpr (nonZeroDivisors.ne_zero s.prop)
  have hl : f.scaleRoots (emb s) ∈ lifts emb :=
    IsLocalization.scaleRoots_commonDenom_mem_lifts _ _ (by rw [hf.leadingCoeff]; exact one_mem _)
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff _).mpr hf)
  obtain ⟨x,hx⟩ := root_integral hm (by rw [hd,natDegree_scaleRoots]; exact hi.natDegree_pos)
  rw [hg] at hx
  have he := scaleRoots_eval₂_mul (p:=f) (RingHom.id _) (x / emb s) (emb s)
  rw [RingHom.id_apply, mul_div_cancel₀ _ hs] at he
  exact ⟨_, (mul_eq_zero.mp (he.symm.trans hx)).resolve_left (pow_ne_zero _ hs)⟩

/-! ### Value group -/

variable (p) in
lemma norm_rat_finite {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = (p : ℝ) ^ (q : ℝ) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let n := Fintype.card (K →ₐ[ℚ_[p]] ℂ_[p])
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨IsAlgClosed.lift⟩
  have h : ‖Algebra.norm ℚ_[p] x‖ = ‖x‖ ^ n := by
    rw [← norm_algebraMap' ℂ_[p], Algebra.norm_eq_prod_embeddings, norm_prod]
    simpa only [Finset.prod_const, Finset.card_univ] using Finset.prod_congr
      (rfl : (Finset.univ : Finset (K →ₐ[ℚ_[p]] ℂ_[p])) = _)
      (fun σ _ => (isometry_algHom σ).norm_map_of_map_zero (map_zero σ) x)
  rw [Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.mpr hx)] at h
  generalize -Padic.valuation (Algebra.norm ℚ_[p] x) = k at h
  refine ⟨k / n, (pow_left_inj₀ (norm_nonneg _) (by positivity) hn.ne').mp ?_⟩
  rw [← h, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]

variable (p) in
lemma norm_rat_alg {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {x : K}
    (ha : IsAlgebraic ℚ_[p] x) (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = (p : ℝ) ^ (q : ℝ) :=
  letI := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  norm_rat_finite p (x:=IntermediateField.AdjoinSimple.gen ℚ_[p] x)
    (fun h => hx (congrArg Subtype.val h))

lemma norm_rat_cp {x : ℂ_[p]} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = (p : ℝ) ^ (q : ℝ) := by
  have hd : DenseRange (algebraMap (Qpbar p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨y,hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact norm_rat_alg p (Algebra.IsAlgebraic.isAlgebraic y)
    (norm_ne_zero_iff.mp (by rwa [hy,norm_ne_zero_iff]))

lemma Flat.norm_rat {x : F} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = (p : ℝ) ^ (q : ℝ) := by
  have Aux {y : F} (hy : y ≠ 0) (h : ‖y‖ ≤ 1) : ∃ q : ℚ, ‖y‖ = (p : ℝ) ^ (q : ℝ) := by
    obtain ⟨a,rfl⟩ := integral h
    rw [norm_emb_sharp]
    exact norm_rat_cp (p:=p) (x:=(sharp a : ℂ_[p])) (by
      apply norm_ne_zero_iff.mp; change ‖sharp a‖ ≠ 0
      rwa [← norm_emb_sharp,norm_ne_zero_iff])
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact Aux hx h
  obtain ⟨q,hq⟩ := Aux (inv_ne_zero hx) (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ h).le)
  exact ⟨-q, by rw [Rat.cast_neg,Real.rpow_neg (by positivity), ← hq,norm_inv,inv_inv]⟩

variable (p) in
lemma Flat.exists_norm (q : ℚ) : ∃ a : F, ‖a‖ = (p : ℝ) ^ (q : ℝ) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (((emb (piT p))⁻¹) ^ q.num) q.den_pos
  refine ⟨a, (pow_left_inj₀ (norm_nonneg _) (by positivity) q.den_pos.ne').mp ?_⟩
  rw [← norm_pow,ha,norm_zpow,norm_inv,norm_piT,inv_inv,← Real.rpow_mul_natCast (by positivity),
    Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne'),Real.rpow_intCast]

end OAI.NumberTheory.Transcendence.FF.Construction
