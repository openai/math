module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkReader
public import OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
import OAI.NumberTheory.Transcendence.MumfordTate.M.Disk
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Approximation by integral model classes

Take a model over ℤ[s], s=pX. U cohomology admits classes
tied to center marking, to order s^n for each n. They therefore
approximate (after pullback) the marked de Rham series.
As they all lie in a fixed finite module, we see the
coefficients in s have bounded denominator; also we obtain
convergence at the Gauss point.

Combines with Reader to get Fontaine compatibility.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial Filter Topology

namespace OAI.NumberTheory.Transcendence.Deep.Rel

open MumfordTate.M

variable {S : Stage} {p : ℕ} [Fact p.Prime] {m : ℕ}
variable (M : Beacon.Model S.beacon (prime p))

open SchemeU LogFam

attribute [local instance] action
attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg

local notation "D" => ofBeacon S p M

public abbrev ModelTie (n : ℕ) (x : (D).H m) : Prop :=
  ((D).tray m).cdga.tied (D).center ((Polynomial.X : ℤ[X])^n) M.beacon.zeta x

variable (m) in
public lemma exists_tie [SchemeU.Facts] (n : ℕ) : ∃ x : (D).H m, ModelTie M n x := by
  have : Module.Finite ℤ[X] (((D).tray m).cdga.cx.hcell S.markCell (S.r + 1 : ℤ)) :=
    SchemeU.Facts.finite M.G M.projective m S.markCell _
  exact (((D).centered m).pow n).lifts _ _

lemma tie_applies [CenterExcision] (b : Bound S S.C.aff m)
    {n : ℕ} {x : (D).H m} (h : ModelTie M n x) :
    S.C.AffTied S.beacon n ((D).toBundle b x) := by
  let := (constMap (S.C.chartLog S.C.aff) (LogSch.spScalars ℚ[X])).scalar
  have h' := CDGACoeffs.tied.map h ((D).pullBundle b).arrow
    (Beacon.centerSitesMap M.cart (Beacon.dvd_scale_X _))
    (k := S.C.centerMap) (centerIn_square _ _)
    ((D).pullBundle_scal b).semilinear
  rw [map_pow, hcellZ_zeta, M.agrees] at h'
  exact MumfordTate.M.Tied.of_dvd h' (pow_dvd_pow_of_dvd (Beacon.dvd_scale_X _) _)

/-! ## Fixed denominator -/

namespace Deno

variable (p)

def Good (d : ℕ) (P : ℚ[X]) : Prop :=
  ∀ j, IsIntegral ℤ (d * ((p : ℚ)⁻¹ ^ j * P.coeff j))

omit [Fact p.Prime] in
lemma exists_good (P : ℚ[X]) : ∃ d, d ≠ 0 ∧ Good p d P := by
  let a (j) := ((p : ℚ)⁻¹ ^ j * P.coeff j)
  refine ⟨∏ j ∈ P.support, (a j).den, Finset.prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _),
    fun j => ?_⟩
  by_cases hj : j ∈ P.support
  · change IsIntegral ℤ (_ * a j)
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) hj
    rw [hk, Nat.cast_mul, mul_comm ((a j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    exact (isIntegral_natCast k).mul (isIntegral_intCast _)
  · rw [notMem_support_iff.mp hj, mul_zero, mul_zero]
    exact isIntegral_zero

variable {p} {d : ℕ} {P Q : ℚ[X]}

omit [Fact p.Prime] in
lemma Good.mono (h : Good p d P) {e : ℕ} (he : d ∣ e) : Good p e P := by
  obtain ⟨k, rfl⟩ := he
  intro j
  rw [Nat.cast_mul, mul_comm (d : ℚ), mul_assoc]
  exact (isIntegral_natCast k).mul (h j)

omit [Fact p.Prime] in
lemma Good.add (h : Good p d P) (g : Good p d Q) : Good p d (P + Q) := by
  intro j
  rw [coeff_add, mul_add, mul_add]
  exact (h j).add (g j)

lemma Good.times_X (h : Good p d P) : Good p d (scale p X * P) := by
  intro j
  simp only [scale, Beacon.scale_X, mul_assoc, coeff_C_mul]
  cases j with
  | zero =>
    simpa using (isIntegral_zero (R := ℤ) (B := ℚ))
  | succ j =>
    rw [coeff_X_mul, pow_succ, mul_assoc, inv_mul_cancel_left₀]
    · exact h j
    · exact_mod_cast (prime p).prop.ne_zero

lemma Good.times (h : Good p d P) (w : ℤ[X]) : Good p d (scale p w * P) := by
  induction w using Polynomial.induction_on with
  | C a =>
    intro j
    rw [scale, Beacon.scale_C, coeff_C_mul, mul_left_comm _ (a : ℚ), mul_left_comm _ (a : ℚ)]
    exact (isIntegral_intCast a).mul (h j)
  | add q r hq hr =>
    rw [map_add, add_mul]
    exact hq.add hr
  | monomial a n hn =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, map_mul, mul_assoc]
    exact hn.times_X

lemma finite_good {V : Type*} [AddCommGroup V] [Module ℤ[X] V] [Module.Finite ℤ[X] V]
    (f : V →ₛₗ[scale p] ℚ[X]) :
    ∃ d, d ≠ 0 ∧ ∀ x : V, Good p d (f x) := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ[X]) (M := V)
  choose d hd hg using fun x => exists_good p (f x)
  refine ⟨∏ x ∈ s, d x, Finset.prod_ne_zero_iff.mpr (fun _ _ => hd _), fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ[X] (s : Set V) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact (hg x).mono (Finset.dvd_prod_of_mem d hx)
  | zero =>
    intro j
    rw [map_zero, coeff_zero, mul_zero, mul_zero]
    exact isIntegral_zero
  | add x y hx hy gx gy =>
    rw [map_add]
    exact gx.add gy
  | smul a x hx gx =>
    rw [map_smulₛₗ, smul_eq_mul]
    exact gx.times _

/-! ## Approximation -/

open scoped PowerSeries LaurentSeries

variable {s : ℚ⟦X⟧} {f : ℕ → ℚ[X]}

/-- Controlled approximation in pre-dilation coordinate. -/
structure Controls (p : ℕ) (s : ℚ⟦X⟧) (f : ℕ → ℚ[X]) : Prop where
  coeff (n j) : j < n → PowerSeries.coeff j s = (f n).coeff j
  good : ∃ d, d ≠ 0 ∧ ∀ n, Good p d (f n)

lemma Controls.denom (h : Controls p s f) :
    ∃ s', MumfordTate.L.PSDenom s' ∧ s = PowerSeries.rescale (p : ℚ) s' := by
  obtain ⟨d,hd,hg⟩ := h.good
  refine ⟨PowerSeries.rescale (p : ℚ)⁻¹ s, ⟨d,hd,fun j => ?_⟩, ?_⟩
  · rw [PowerSeries.coeff_rescale, h.coeff (j+1) j (Nat.lt_succ_self _)]
    exact hg _ _
  ext j
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (prime p).prop.ne_zero
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hp)]

open Rat.AbsoluteValue

lemma Controls.limit (h : Controls p s f) :
    Tendsto (fun n => aeval (PX.Xk p) (f n)) atTop (𝓝 (PX.eval p s)) := by
  obtain ⟨d,hd,hg⟩ := h.good
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (prime p).prop.ne_zero
  have hp0 : 0 < padic p p := (padic p).pos hp
  have hd0 : 0 < padic p d := (padic p).pos (by exact_mod_cast hd)
  have hp1 : padic p p < 1 := by
    rw [PX.padic_apply, Rat.cast_natCast]
    exact Padic.norm_p_lt_one
  have af (P : ℚ[X]) :
      aeval (PX.Xk p) P = ∑' j, (P.coeff j : PX.K p) * PX.Xk p ^ j := by
    rw [tsum_eq_sum (s := P.support)]
    · rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
      simp
    · intro j hj
      rw [notMem_support_iff.mp hj, Rat.cast_zero, zero_mul]
  have es : PX.eval p s = ∑' j, ((PowerSeries.coeff j s : ℚ) : PX.K p) * PX.Xk p ^ j := by
    rw [PX.eval, ← (Nat.cast_injective (R := ℤ)).tsum_eq]
    · simp [LaurentSeries.coeff_coe_powerSeries]
    · intro j hj
      by_cases hn : 0 ≤ j
      · exact ⟨_, Int.toNat_of_nonneg hn⟩
      · exact False.elim (hj (by simp [PowerSeries.coeff_coe, not_le.mp hn]))
  simp_rw [af]
  rw [es]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hp0.le hp1).div_const (padic p d)) ?_ (.of_forall ?_)
  · intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [h.coeff n j hn]
  intro n j
  rw [norm_mul, norm_pow, PX.norm_Xk, one_pow, mul_one, PX.norm_rat, ← PX.padic_apply,
    le_div_iff₀' hd0]
  have z := Arith.abv_le_one_of_isIntegral (PX.padic_nonarch p) (hg n j)
  rwa [map_mul, map_mul, map_pow, map_inv₀, inv_pow,
       mul_left_comm, inv_mul_le_iff₀ (pow_pos hp0 j), mul_one] at z

end Deno

attribute [local irreducible] DR

variable [CenterExcision] [NcfFacts] [SchemeU.Facts]
variable {I : Type} (e : S.C.AffBasis S.r I) (b : Bound S S.C.aff m)
variable (x : ℕ → (ofBeacon S p M).H m) (hx : ∀ n, ModelTie M n (x n))

include hx in
lemma controls (i : I) : Deno.Controls p (S.series e i)
    (fun n => e.repr ((D).toBundle b (x n)) i) := by
  have unif : S.C.UniformChart S.C.aff S.markCell := S.freeBC _
  have := (D).finite m
  obtain ⟨d,hd,hg⟩ := Deno.finite_good ((e.coord i).comp ((D).toBundle b))
  refine ⟨fun n j hj => ?_, d, hd, fun n => hg (x n)⟩
  exact unif.coeff_series e (tie_applies M b (hx n)) i hj

include hx in
public lemma limit (i : I) :
    Tendsto (fun n => aeval (PX.Xk p) (e.repr ((D).toBundle b (x n)) i)) atTop
      (𝓝 (PX.eval p (S.series e i))) :=
  (controls M e b x hx i).limit

public theorem _root_.OAI.NumberTheory.Transcendence.MumfordTate.M.MarkerDenom.assemblyStep : MarkerDenom := by
  constructor
  intro S p h I _ e i
  have : Fact p.val.Prime := ⟨p.prop⟩
  obtain ⟨M⟩ := h.2
  obtain ⟨m,b⟩ := (eventually_bound S S.C.aff).exists
  choose x hx using exists_tie (S := S) (p := p.val) m M
  exact (controls (p := p.val) M e b x hx i).denom

end OAI.NumberTheory.Transcendence.Deep.Rel
