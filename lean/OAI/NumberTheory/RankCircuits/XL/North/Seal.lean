module
public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Normed.Ring.Ultra

public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import OAI.Algebra.Order.MultiplicationBounds
/-! # Integers and residue -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

private def ice : ValuationSubring (QL p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq, norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total _ _).imp_right fun h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h

/-- Integers in QL. -/
def OL : Type := ice p

@[no_expose] instance : NormedCommRing (OL p) := inferInstanceAs (NormedCommRing (ice p).toSubring)
instance : IsDomain (OL p) := inferInstanceAs (IsDomain (ice p))
instance : ValuationRing (OL p) := inferInstanceAs (ValuationRing (ice p))
@[no_expose] instance : Algebra (OL p) (QL p) := inferInstanceAs (Algebra (ice p) (QL p))
instance : IsFractionRing (OL p) (QL p) := inferInstanceAs (IsFractionRing (ice p) (QL p))
instance : Coe (OL p) (QL p) := ⟨algebraMap (OL p) (QL p)⟩

lemma norm_ratQL (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

lemma norm_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], norm_ratQL]
  rfl

lemma bound_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1 := by
  rw [norm_intQL]
  apply PadicInt.norm_le_one

lemma norm_p : ‖((p : ℕ) : QL p)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL, Padic.norm_p]

lemma norm_p_lt_one : ‖((p : ℕ) : QL p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL]
  exact Padic.norm_p_lt_one

instance : NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _ => by rw [Algebra.smul_def, norm_mul, norm_intQL]⟩

@[no_expose] instance : Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra

instance : IsScalarTower ℤ_[p] (OL p) (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

namespace OL
variable {p}

def mk (x : QL p) (h : ‖x‖ ≤ 1) : OL p := ⟨x,h⟩

@[simp] lemma coe_mk (x : QL p) (h : ‖x‖ ≤ 1) : (mk x h : QL p) = x := by rfl

lemma coe_injective : Function.Injective ((↑) : OL p → QL p) := Subtype.val_injective

@[ext] lemma ext {x y : OL p} : (x : QL p) = y → x = y := fun h => coe_injective h

@[simp] lemma norm_coe (x : OL p) : ‖(x : QL p)‖ = ‖x‖ := by rfl

lemma bound (x : OL p) : ‖(x : QL p)‖ ≤ 1 := x.2

lemma norm_le_one (x : OL p) : ‖x‖ ≤ 1 := x.2

lemma coe_int (x : ℤ_[p]) :
    (algebraMap _ (OL p) x : QL p) = algebraMap ℤ_[p] (QL p) x := by rfl

instance : CharZero (OL p) := by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h

instance : IsUltrametricDist (OL p) := inferInstanceAs (IsUltrametricDist (ice p))

instance : NormMulClass (OL p) :=
  ⟨fun x y => norm_mul (x : QL p) y⟩

instance : NormSMulClass ℤ_[p] (OL p) := ⟨fun a x => by
  rw [Algebra.smul_def, norm_mul, ← norm_coe (algebraMap _ _ a), coe_int, norm_intQL]⟩

instance : NormSMulClass (OL p) (QL p) :=
  ⟨fun a x => norm_mul (a : QL p) x⟩

lemma isometry_coe : Isometry ((↑) : OL p → QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe

lemma dvd_iff {x y : OL p} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx := eq_or_ne x 0
  · simp_all
  have hx' : (x : QL p) ≠ 0 := (map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y : QL p) / x) ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_coe, norm_coe]
    exact h
  · ext
    rw [map_mul, coe_mk, mul_div_cancel₀ _ hx']

instance : NormOneClass (OL p) := NormMulClass.toNormOneClass

lemma isUnit_iff {x : OL p} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one, x.norm_le_one.ge_iff_eq]

end OL

open IsLocalRing

/-- Residue field. -/
def kL : Type := ResidueField (OL p)

@[no_expose] instance : Field (kL p) := inferInstanceAs (Field (ResidueField (OL p)))
instance : TopologicalSpace (kL p) := ⊥
instance : DiscreteTopology (kL p) := ⟨rfl⟩

@[no_expose] instance : Algebra (OL p) (kL p) := (residue (OL p)).toAlgebra

abbrev red : OL p →+* kL p := algebraMap (OL p) (kL p)

lemma red_surjective : Surjective (red p) := residue_surjective

lemma red_zero_iff {x : OL p} : red p x = 0 ↔ ‖x‖ < 1 := by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x ↔ _
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm

lemma red_eq_iff {x y : OL p} : red p x = red p y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

instance : CharP (kL p) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p), red_zero_iff, ← OL.norm_coe, map_natCast]
  exact norm_p_lt_one p

instance : Algebra (ZMod p) (kL p) := ZMod.algebra _ _

lemma locally_red : IsLocallyConstant (red p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]

lemma continuous_red : Continuous (red p) := (locally_red p).continuous

lemma red_int (x : ℤ_[p]) :
    red p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp

instance : ContinuousSMul (OL p) (kL p) := continuousSMul_of_algebraMap _ _ (continuous_red p)

/-- Reduction (zero on nonintegers). -/
def small (x : QL p) : kL p := if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0

lemma small_coe (x : OL p) : small p x = red p x := by
  simp only [small, dite_eq_left x.bound]
  rfl

lemma small_of_bound {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = red p (OL.mk x hx) :=
  dite_eq_left hx

lemma small_out {x : QL p} (hx : ¬‖x‖ ≤ 1) : small p x = 0 := dite_eq_right hx

lemma small_zero_iff {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = 0 ↔ ‖x‖ < 1 := by
  rw [small_of_bound p hx, red_zero_iff]
  rfl

lemma small_ne_zero {x : QL p} : small p x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne, small_zero_iff p hx, not_lt, hx.ge_iff_eq]
  · simp [small_out p hx, (lt_of_not_ge hx).ne']

lemma small_eq_iff {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x = small p y ↔ ‖x - y‖ < 1 := by
  rw [small_of_bound p hx, small_of_bound p hy, red_eq_iff]
  rfl

lemma small_int (x : ℤ_[p]) :
    small p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  rw [← OL.coe_int, small_coe, red_int]

@[simp] lemma small_zero : small p 0 = 0 := by simpa using small_int p 0
@[simp] lemma small_one : small p 1 = 1 := by simpa using small_int p 1
@[simp] lemma small_natCast (n : ℕ) : small p n = n := by simpa using small_int p n
@[simp] lemma small_intCast (n : ℤ) : small p n = n := by simpa using small_int p n

lemma small_add {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y) = small p x + small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add, small_coe, small_coe, small_coe, map_add]

lemma small_sub {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y) = small p x - small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub, small_coe, small_coe, small_coe, map_sub]

lemma small_mul {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y) = small p x * small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul, small_coe, small_coe, small_coe, map_mul]

@[simp] lemma small_neg (x : QL p) : small p (-x) = -small p x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa using small_sub p (by simp : ‖(0 : QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx), small_out p hx, neg_zero]

@[simp] lemma small_pow (x : QL p) (n : ℕ) : small p (x^n) = small p x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow, small_coe, small_coe, map_pow]
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : 1 < ‖x^n‖ := by rw [norm_pow]; exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge, small_out p hx, zero_pow hn]

@[simp] lemma small_inv (x : QL p) : small p x⁻¹ = (small p x)⁻¹ := by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le, inv_mul_cancel₀, small_one]
    intro h; simp [h] at hx
  have h (x : QL p) : ‖x‖ ≠ 1 → small p x = 0 := by simpa using (small_ne_zero p (x := x)).not.mpr
  rw [h _ hx, h _ (by simpa using hx), inv_zero]

lemma small_of_close {x y : QL p} (h : ‖x - y‖ < 1) : small p x = small p y := by
  have trans (x y : QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy), small_out p hy]

lemma locally_small : IsLocallyConstant (small p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])

instance : IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))

lemma OL.norm_int (x : ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x

instance : IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x := by rw [OL.isUnit_iff, OL.norm_int, PadicInt.isUnit_iff]; exact id

open Polynomial

instance : IsIntegrallyClosed (OL p) := inferInstanceAs (IsIntegrallyClosed (ice p))

lemma integral_iff (x : QL p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have : IsIntegral (OL p) x := h.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have h := (spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x ≤ 1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, he, _, hf⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨f, hf, ?_⟩
  change aeval x f = 0
  rw [← aeval_map_algebraMap ℚ_[p], he, minpoly.aeval]

instance : Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x => (isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩

instance : IsAlgClosed (kL p) := by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl : f ∈ lifts (red p) := (lifts_iff_coeff_lifts _).mpr fun _ => red_surjective p _
  obtain ⟨g, he, hd, hg⟩ := lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := QL p) OL.coe_injective g
    (by rw [hd]; exact hir.degree_pos.ne')
  have hint : IsIntegral (OL p) x := ⟨g, hg, hx⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0 : g.eval x = 0 := by simpa using hx
  exact ⟨red p x, by rw [← he, eval_map, eval₂_at_apply, hx0, map_zero]⟩

instance : IsAlgClosure (ZMod p) (kL p) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x => (red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic
