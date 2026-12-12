module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkEtZero
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Local properties of formal scalars

For a fortified stage and a formal scalar, show

* bounded global denominator,
* decay at p,
* evaluation at Gauss agrees with evaluation on the Gauss marker.

We use formal disks on the integral model to clear scalar evaluations and
thus obtain Laurent expansions. These are locally bounded, and decay at p,
by inspection (clear a constant denominator and a monomial). The bounded
global denominator follows by the scalar's monic dependence and
multiplicativity of Gauss norms.

To compare to the Gauss marker, specialize a formal disk to the valuation
ring by evaluation, using s=pX.
-/

open Polynomial IsLocalRing

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Deep LaurentSeries
open scoped PowerSeries

section

lemma norm_bound_root (v : AbsoluteValue ℚ ℝ) (hv : IsNonarchimedean v)
    (P : Polynomial ℚ⸨X⸩) (hP : P.Monic)
    {s : ℚ⸨X⸩} (hr : P.IsRoot s) (hs : LaurentBounded v s)
    (c : ℝ) (h : ∀ i j, v ((P.coeff i).coeff j) ≤ c) (j) :
    v (s.coeff j) ≤ c := by
  obtain ⟨Ω, _, _, _, _, σ, hσ⟩ := Gauss.exists_laurent v hv
  refine (hσ.coeff_le hs j).trans (abv_root_le (NormedField.toAbsoluteValue Ω)
    IsUltrametricDist.norm_add_le_max (hP.map σ).ne_zero (by
      rw [IsRoot, eval_map, eval₂_at_apply, hr, map_zero]) (fun i => ?_))
  rw [(hP.map σ).leadingCoeff, map_one, mul_one, coeff_map]
  exact hσ.norm_le (h i)

lemma denom_root (P : Polynomial ℚ⸨X⸩) (hP : P.Monic)
    {s : ℚ⸨X⸩} (hr : P.IsRoot s)
    (hs : ∀ (v : AbsoluteValue ℚ ℝ), IsNonarchimedean v → LaurentBounded v s)
    (hd : ∀ i, HasDenom (P.coeff i)) :
    HasDenom s := by
  obtain ⟨d, nd, hi⟩ := HasDenom.common (fun i : P.support => hd i)
  refine ⟨d, nd, fun j => (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
  have pos : 0 < v.abv d := v.abv.pos (by exact_mod_cast nd)
  rw [map_mul, mul_comm, ← le_div_iff₀ pos]
  refine norm_bound_root v.abv v.isNonarchimedean P hP hr (hs _ v.isNonarchimedean) _ (fun i k => ?_) j
  rw [le_div_iff₀ pos, mul_comm, ← map_mul]
  by_cases h : P.coeff i = 0
  · simp [h]
  exact abv_le_one_of_isIntegral v.isNonarchimedean (hi ⟨i, mem_support_iff.mpr h⟩ k)

end

namespace MumfordTate.M.Stage

section
variable [EtCellPBC.{0}] {S : Stage} {n : ℕ} [NeZero n]
variable {f : S.EtScalar n} {s : ℚ⸨X⸩}

lemma FormalScalar.denom_bound (h : FormalScalar f s)
    (hs : ∀ (v : AbsoluteValue ℚ ℝ), IsNonarchimedean v → LaurentBounded v s) :
    HasDenom s := by
  let w := S.standardSeed n
  obtain ⟨P,hP,hx⟩ := f.integral w.x w.on w.y
  refine denom_root _ (hP.map (algebraMap S.R ℚ⸨X⸩)) ?_ hs ?_
  · rw [IsRoot, eval_map]
    apply w.i.injective
    have e : w.i.comp (algebraMap S.R ℚ⸨X⸩) = S.ev w.x w.on := RingHom.ext w.comm
    have ee : w.i s = f.val _ w.on w.y := h
    rwa [hom_eval₂, e, ee, map_zero]
  · intro i
    rw [coeff_map]
    exact S.base.hasDenom _

end

variable (S : Stage) {n : ℕ} {p : Nat.Primes}
variable {R : Type} [CommRing R]

attribute [local instance] localConstant StrictHenselian.power gaussFact gaussStrict
attribute [local irreducible] CxSh.god Cell.Along.pullHet

/-! Formal disk on a model. -/

abbrev mDiskGroup (M : Beacon.Model S.beacon p) (R : Type) [CommRing R] (n : ℕ) :=
  S.mGroup M (PowerSeries.X (R := R)) n

def IsModelDisk {M : Beacon.Model S.beacon p} (u : S.mDiskGroup M R n) : Prop :=
  S.mMove M (x := PowerSeries.X) (y := (0 : R))
    PowerSeries.constantCoeff PowerSeries.constantCoeff_X u = S.mZero M R n

lemma disk_exists (M : Beacon.Model S.beacon p)
    (R : Type) [CommRing R] [StrictHenselian R] [EtCellPBC.{0}] (n : ℕ) [NeZero n] :
    ∃ u : S.mDiskGroup M R n, S.IsModelDisk u :=
  (S.mMove_bijective M (x := PowerSeries.X) (y := (0 : R))
    PowerSeries.constantCoeff PowerSeries.constantCoeff_X n).2 (S.mZero M R n)

variable {S} {M : Beacon.Model S.beacon p}
variable {u : S.mDiskGroup M R n}
variable {K : Type}

section

variable [Field K]

abbrev inflated (p : Nat.Primes) (i : R →+* K) :=
  (PowerSeries.rescale (p.val : K)).comp (PowerSeries.map i)

lemma inflated_X (i : R →+* K) :
    inflated p i PowerSeries.X = p.val * PowerSeries.X (R := K) := by
  simp [inflated]

lemma co_inflated (p : Nat.Primes) (i : R →+* K) :
    PowerSeries.constantCoeff.comp (inflated p i) = i.comp PowerSeries.constantCoeff := by
  apply RingHom.ext
  intro b
  rw [inflated, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

abbrev swollen (p : Nat.Primes) (i : R →+* K) :=
  (powerIn K).comp (inflated p i)

lemma swollen_X (i : R →+* K) : swollen p i PowerSeries.X = p.val * XX K := by
  rw [swollen, RingHom.comp_apply, inflated_X, map_mul, map_natCast, powerIn_X]

variable [CenterExcision] [EtCellPBC.{0}] [NeZero n] [IsAlgClosed K] [CharZero K]

lemma IsModelDisk.exit (h : S.IsModelDisk u) (i : R →+* K) :
    S.mExit M (inflated p i) (inflated_X i) u = S.etDisk K n := by
  apply S.eq_etDisk
  rw [etMove_mExit, ← S.mExit_zero M i]
  unfold IsModelDisk at h
  rw [← h, mExit_mMove]
  exact S.mExit_same M (co_inflated p i) _

lemma IsModelDisk.exit_full (h : S.IsModelDisk u) (i : R →+* K) :
    S.mExit M (swollen p i) (swollen_X i) u = S.etLaurent K n := by
  rw [etLaurent, ← h.exit i, etMove_mExit]

end

lemma coeff_factor {T : Type} [CommRing T] (j : R⟦X⟧ →+* T)
    (e : j PowerSeries.X = 0) :
    j = (j.comp PowerSeries.C).comp PowerSeries.constantCoeff := by
  apply RingHom.ext
  intro b
  rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
  obtain ⟨d,hd⟩ : PowerSeries.X ∣ b - PowerSeries.C (PowerSeries.constantCoeff b) :=
    PowerSeries.X_dvd_iff.mpr (by simp)
  rw [hd, map_mul, e, zero_mul]

section

variable [EtCellPBC.{0}] [NeZero n]

lemma IsModelDisk.gauss (h : S.IsModelDisk u) (j : R⟦X⟧ →+* gaussRing p)
    (e : j PowerSeries.X = gaussS p) :
    S.mMove M j e u = S.mGauss M n := by
  apply (S.mMove_bijective M (residue _) (residue_s p) n).1
  rw [mGauss_residue, ← S.mMove_zero M (((residue _).comp j).comp PowerSeries.C)]
  unfold IsModelDisk at h
  rw [← h, mMove_twice, mMove_twice]
  exact S.mMove_same M (coeff_factor _ (by rw [RingHom.comp_apply, e, residue_s])) _

end

open Arith.Local

lemma eval_integers [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (x : integers K) (nz : x ≠ 0) (h : ‖x‖ < 1) :
    ∃ j : (integers K)⟦X⟧ →+* integers K, j PowerSeries.X = x ∧
      ∀ b, HasSum (fun k => PowerSeries.coeff k b * x ^ k) (j b) := by
  have : IsLinearTopology (integers K) (integers K) :=
    IsLinearTopology.mk_of_hasBasis _ (isAdic_span nz h).hasBasis_nhds_zero
  have hi : Continuous (RingHom.id (integers K)) := continuous_id
  have hx : PowerSeries.HasEval x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  refine ⟨PowerSeries.eval₂Hom hi hx, ?_, fun b => ?_⟩
  · rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  · rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.hasSum_eval₂ hi hx b

lemma eval_gauss (p : Nat.Primes) :
    ∃ j : (gaussRing p)⟦X⟧ →+* gaussRing p, j PowerSeries.X = gaussS p ∧
      ∀ b, HasSum (fun k => gaussIncl p (PowerSeries.coeff k b) *
        (p.val * PX.Xc p.val)^k) (gaussIncl p (j b)) := by
  have nz : gaussS p ≠ 0 := by
    refine ne_zero_of_map (show gaussIncl p (gaussS p) ≠ 0 from ?_)
    rw [gaussIncl_s]
    exact mul_ne_zero (by exact_mod_cast p.prop.ne_zero) (norm_ne_zero_iff.mp (by
      rw [PX.norm_Xc]; exact one_ne_zero))
  have hx : ‖gaussS p‖ < 1 :=
    mem_maximalIdeal_iff_norm.mp ((residue_eq_zero_iff _).mp (residue_s p))
  obtain ⟨j,e,h⟩ := eval_integers (gaussS p) nz hx
  refine ⟨j,e,fun b => ?_⟩
  simpa only [Function.comp_def, map_mul, map_pow, gaussIncl_s] using
    (h b).map (gaussIncl p) continuous_subtype_val

open HahnSeries

abbrev clearing (k : ℕ) (d : ℤ) : ℚ⸨X⸩ := single (k : ℤ) (d : ℚ)

lemma clearing_eq (k : ℕ) (d : ℤ) : clearing k d = XX ℚ ^ k * d := by
  rw [XX, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := ℚ)), C_apply,
    single_pow, single_mul_single]
  simp [clearing]

lemma clearing_undo (s : ℚ⸨X⸩) (k : ℕ) (d : ℤ) (hd : d ≠ 0) :
    s * clearing k d * single (-(k:ℤ)) (d:ℚ)⁻¹ = s := by
  rw [mul_assoc, clearing, single_mul_single, add_neg_cancel, mul_inv_cancel₀ (by exact_mod_cast hd)]
  simp

variable [EtCellPBC.{0}] [CenterExcision] [NeZero n] {f : S.EtScalar n} {s : ℚ⸨X⸩}

lemma FormalScalar.clear (h : FormalScalar f s) (hS : S.Fortified p)
    (M : Beacon.Model S.beacon p) (R : Type) [CommRing R] [StrictHenselian R] :
    ∃ (k : ℕ) (d : ℤ), d ≠ 0 ∧ ∃ b : R⟦X⟧,
      (∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (i : R →+* K),
        laurier K (s * clearing k d) = swollen p i b) ∧
      (∀ j : R⟦X⟧ →+* gaussRing p, j PowerSeries.X = gaussS p →
        f.val _ (S.on_Xc p.val) (S.gaussClass M (ZMod n)) * (PX.Xc p.val ^ k * d) =
          gaussIncl p (j b)) := by
  obtain ⟨Q,hQ,hs⟩ := hS.1
  have hunit : IsUnit (integralAt (PowerSeries.X (R := R)) Q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply, comp_integralAt,
      PowerSeries.constantCoeff_X, integralAt, coe_eval₂RingHom, eval₂_at_zero, hQ, map_one]
    exact isUnit_one
  obtain ⟨u,hu⟩ := S.disk_exists M R n
  obtain ⟨k,d,nd,b,hb⟩ := f.clearModel M u hs hunit
  refine ⟨k,d,nd,b,?_,?_⟩
  · intro K _ _ _ i
    rw [map_mul, clearing_eq, map_mul, map_pow, map_XX, map_intCast,
      h.agree, ← hu.exit_full i]
    exact hb _ _ (swollen_X i) _
  · intro j e
    rw [gaussClass_eq, ← hu.gauss j e, mExit_mMove]
    exact hb _ _ (show ((gaussIncl p).comp j) PowerSeries.X = p.val * PX.Xc p.val by
      rw [RingHom.comp_apply, e, gaussIncl_s]) _

lemma FormalScalar.bounded (h : FormalScalar f s) (hS : S.Fortified p)
    (v : AbsoluteValue ℚ ℝ) (hv : IsNonarchimedean v) :
    LaurentBounded v s := by
  obtain ⟨K,_,_,_,_,i,hi⟩ := Gauss.exists_algClosed v hv
  have := (RingHom.charZero_iff i.injective).mp (inferInstance : CharZero ℚ)
  rw [Subsingleton.elim i (algebraMap ℚ K)] at hi
  have := strictHenselian_val (integers K)
  obtain ⟨k,d,nd,b,hb,-⟩ := h.clear hS hS.2.some (integers K)
  rw [← clearing_undo s k d nd]
  refine LaurentBounded.mul ⟨1, fun j => ?_⟩ (.single ..) hv
  let g := algebraMap (integers K) K
  have hc (j) : ‖(swollen p g b).coeff j‖ ≤ 1 := by
    change ‖((inflated p g b : K⸨X⸩)).coeff j‖ ≤ 1
    rw [PowerSeries.coeff_coe]
    split
    · simp
    · rw [inflated, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
          norm_mul, norm_pow]
      have hp : ‖(p.val : K)‖ ≤ 1 := by
        rw [← map_natCast (algebraMap ℚ K), hi]
        exact hv.apply_natCast_le_one (by simp) (map_one v)
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
        (mem_integers.mp (PowerSeries.coeff _ b).property)
  rw [← hi, ← coeff_mapHom]
  exact hb g ▸ hc j

omit [EtCellPBC] [CenterExcision] in
lemma gauss_criterion {q : ℕ} [Fact q.Prime] (s : ℚ⸨X⸩) (z : PX.C q)
    (h : HasSum (fun i : ℤ => ((s.coeff i : ℚ) : PX.C q) * PX.Xc q ^ i) z) :
    PX.Decays q s ∧ algebraMap (PX.K q) (PX.C q) (PX.eval q s) = z := by
  have e (x : ℚ) : ‖(x : PX.C q)‖ = Rat.AbsoluteValue.padic q x := by
    rw [← map_ratCast (algebraMap (PX.K q) (PX.C q)), norm_algebraMap', PX.norm_rat, PX.padic_apply]
  have d : PX.Decays q s := by
    simpa only [PX.Decays, LaurentDecay, norm_mul, norm_zpow, PX.norm_Xc, one_zpow, mul_one, e] using
      (tendsto_zero_iff_norm_tendsto_zero.mp h.summable.tendsto_cofinite_zero)
  refine ⟨d, HasSum.unique ?_ h⟩
  simpa only [Function.comp_def, map_mul, map_zpow₀, map_ratCast, PX.map_Xk] using
    (PX.hasSum_eval d).map _ (continuous_algebraMap (PX.K q) (PX.C q))

omit [EtCellPBC] [CenterExcision] in
lemma gauss_cleared {w : ℚ⸨X⸩} {b : (gaussRing p)⟦X⟧}
    (h : laurier (PX.C p.val) w = swollen p (gaussIncl p) b)
    {z : PX.C p.val}
    (hs : HasSum (fun i => gaussIncl p (PowerSeries.coeff i b) *
      (p.val * PX.Xc p.val)^i) z) :
    PX.Decays p.val w ∧ algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val w) = z := by
  apply gauss_criterion
  have e (i) : (w.coeff i : PX.C p.val) =
      (inflated p (gaussIncl p) b : (PX.C p.val)⸨X⸩).coeff i := by
    change algebraMap ℚ (PX.C p.val) _ = _
    rw [← coeff_mapHom, ← laurier, h]
    rfl
  simp_rw [e]
  rw [← Function.Injective.hasSum_iff (g := fun n : ℕ => (n : ℤ)) Nat.cast_injective]
  · exact hs.congr_fun fun i => by
      rw [Function.comp_apply, zpow_natCast, LaurentSeries.coeff_coe_powerSeries, inflated,
        RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_pow,
        ← mul_assoc, mul_comm ((p.val : PX.C p.val) ^ _)]
  · intro i hi
    have hi' : i < 0 := lt_of_not_ge fun h => hi ⟨_, Int.toNat_of_nonneg h⟩
    simp [PowerSeries.coeff_coe, hi']

lemma FormalScalar.gauss (h : FormalScalar f s) (hS : S.Fortified p)
    (M : Beacon.Model S.beacon p) :
    PX.Decays p.val s ∧ algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val s) =
      f.val _ (S.on_Xc p.val) (S.gaussClass M (ZMod n)) := by
  obtain ⟨k,d,nd,b,hb,he⟩ := h.clear hS M (gaussRing p)
  obtain ⟨j,e,hs⟩ := eval_gauss p
  obtain ⟨dec, eq⟩ := gauss_cleared (hb _) (hs b)
  have d0 : PX.Decays p.val s := by
    rw [← clearing_undo s k d nd]
    exact dec.mul (.single ..)
  have nonzero : PX.Xc p.val ^ k * (d : PX.C p.val) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [PX.norm_Xc]; exact one_ne_zero)))
      (by exact_mod_cast nd)
  refine ⟨d0, mul_right_cancel₀ nonzero ?_⟩
  rw [he j e, ← eq, PX.eval_mul d0 (.single ..), map_mul, PX.eval_single, map_mul,
    map_ratCast, Rat.cast_intCast, zpow_natCast, map_pow, PX.map_Xk, mul_comm (d : PX.C p.val)]

public theorem FormalScalar.reading (h : FormalScalar f s) (hS : S.Fortified p)
    (ha : ScalarArch f s) : ScalarReading p (S.standardSeed n) f s :=
  ⟨h, ha, h.denom_bound (h.bounded hS), (h.gauss hS hS.2.some).1, fun M => (h.gauss hS M).2⟩

end MumfordTate.M.Stage
end OAI.NumberTheory.Transcendence
