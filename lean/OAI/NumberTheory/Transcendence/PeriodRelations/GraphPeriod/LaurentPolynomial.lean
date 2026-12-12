module

public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerMeasure

/-! # Basic API for LPoly and malog -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod

namespace LPoly

open AddMonoidAlgebra

variable {n : ℕ} {K A B : Type*}

section Mon
variable [CommMonoid A] [CommMonoid B]

lemma mon_zero (z : Fin n → Aˣ) : mon z 0 = 1 := by simp [mon]

lemma mon_add (z : Fin n → Aˣ) (a b : Fin n → ℤ) : mon z (a+b) = mon z a * mon z b := by
  simp [mon, zpow_add, Finset.prod_mul_distrib]

lemma mon_neg (z : Fin n → Aˣ) (a : Fin n → ℤ) : mon z (-a) = (mon z a)⁻¹ := by
  simp [mon, Finset.prod_inv_distrib]

lemma mon_single (z : Fin n → Aˣ) (i : Fin n) (k : ℤ) :
    mon z (Pi.single i k) = z i ^ k := by
  simp [mon, Pi.single_apply, apply_ite]

lemma map_mon (f : Aˣ →* Bˣ) (z : Fin n → Aˣ) (a : Fin n → ℤ) :
    f (mon z a) = mon (f ∘ z) a := by
  simp [mon]

lemma map_coe_mon (f : A →* B) (z : Fin n → Aˣ) (a : Fin n → ℤ) :
    f (mon z a) = (mon (Units.map f ∘ z) a : B) := by
  exact congrArg Units.val (map_mon (Units.map f) z a)

end Mon

section Eval
variable [CommSemiring K] [CommSemiring A] [Algebra K A] [CommSemiring B]

lemma eval_single (z : Fin n → Aˣ) (a : Fin n → ℤ) (c : K) :
    eval z (single a c) = algebraMap K A c * mon z a := by
  rw [eval, lift_single, Algebra.smul_def]
  rfl

lemma eval_eq_sum (z : Fin n → Aˣ) (p : LPoly K n) :
    eval z p = ∑ a ∈ p.coeff.support, algebraMap K A (p.coeff a) * mon z a := by
  rw [eval, lift_apply]
  simp only [Finsupp.sum, Algebra.smul_def]
  rfl

lemma map_eval [Algebra K B] (f : A →ₐ[K] B) (z : Fin n → Aˣ) (p : LPoly K n) :
    f (eval z p) = eval (Units.map f.toMonoidHom ∘ z) p := by
  simp only [eval_eq_sum, map_sum, map_mul, AlgHom.commutes,
    show ∀ a, f (mon z a) = _ from map_coe_mon f.toMonoidHom z]

lemma eval_map_of_compatible [Algebra B A] (f : K →+ B)
    (hf : ∀ c, algebraMap B A (f c) = algebraMap K A c) (z : Fin n → Aˣ) (p : LPoly K n) :
    eval z (p.map f) = eval z p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [AddMonoidAlgebra.map_add, map_add, map_add, h₁, h₂]
  | single => rw [map_single, eval_single, eval_single, hf]

lemma eval_map [Algebra K B] [Algebra B A] [IsScalarTower K B A]
    (z : Fin n → Aˣ) (p : LPoly K n) :
    eval z (p.map (algebraMap K B).toAddMonoidHom) = eval z p :=
  eval_map_of_compatible _ (fun c => (IsScalarTower.algebraMap_apply K B A c).symm) _ _

lemma continuous_eval [TopologicalSpace A] [IsTopologicalSemiring A] (p : LPoly K n) :
    Continuous (fun z : Fin n → Aˣ => eval z p) := by
  simp only [eval_eq_sum, mon]
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (Units.continuous_val.comp
    (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (a i)))

end Eval

open scoped ComplexConjugate

lemma star_add (p q : LPoly qbar n) :
    star (p+q) = star p + star q := by
  simp [star, AddMonoidAlgebra.map_add, mapDomain_add]

lemma star_zero : star (0 : LPoly qbar n) = 0 := by
  simp [star]

lemma star_single (a : Fin n → ℤ) (c : qbar) :
    star (single a c) = single (-a) (Arith.conjQ c) := by
  simp [star]

lemma star_coeff (p : LPoly qbar n) (a : Fin n → ℤ) :
    (star p).coeff a = Arith.conjQ (p.coeff (-a)) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [star_zero]
  | add _ _ h₁ h₂ => simp [star_add, h₁, h₂]
  | single b c =>
    simp [star_single, Finsupp.single_apply, neg_eq_iff_eq_neg, apply_ite]; grind

lemma star_star (p : LPoly qbar n) : star (star p) = p := by
  ext
  simp [star_coeff]

lemma star_ne_zero {p : LPoly qbar n} (hp : p ≠ 0) : star p ≠ 0 := by
  intro h
  exact hp (by rw [← star_star p, h, star_zero])

lemma eval_star (z w : Fin n → ℂˣ) (h : ∀ i, (w i : ℂ) = (conj (z i : ℂ))⁻¹)
    (p : LPoly qbar n) :
    eval w (star p) = conj (eval z p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [star_zero]
  | add _ _ h₁ h₂ => simp [star_add, h₁, h₂]
  | single =>
    rw [star_single, eval_single, eval_single]
    simp [mon, h]

lemma coe_toUnit (t : UnitAddCircle) : (toUnit t : ℂ) = t.toCircle := rfl

lemma norm_toUnit (t : UnitAddCircle) : ‖(toUnit t : ℂ)‖ = 1 := by
  simp [coe_toUnit]

lemma coe_toUnit_mk (t : ℝ) :
    (toUnit t : ℂ) = Complex.exp (2 * Real.pi * Complex.I * t) := by
  rw [coe_toUnit, AddCircle.toCircle_apply_mk]
  simp
  congr 1
  ring

lemma continuous_toUnit : Continuous toUnit := by
  refine Units.continuous_iff.mpr ?_
  have h : Continuous (Units.val ∘ toUnit) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 1))
  refine ⟨h, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ (fun t => (toUnit t).ne_zero)

lemma toUnit_zero : toUnit 0 = 1 := by ext; simp [coe_toUnit]

lemma toUnit_add (x y : UnitAddCircle) : toUnit (x+y) = toUnit x * toUnit y := by
  apply Units.ext
  simp [coe_toUnit, AddCircle.toCircle_add]

lemma toUnit_neg (x : UnitAddCircle) : toUnit (-x) = (toUnit x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← toUnit_add, neg_add_cancel, toUnit_zero])

lemma norm_mon_toUnit (t : Fin n → UnitAddCircle) (a : Fin n → ℤ) :
    ‖(mon (toUnit ∘ t) a : ℂ)‖ = 1 := by
  simp [mon, norm_prod, norm_toUnit]

lemma continuous_torus_eval [CommSemiring K] [Algebra K ℂ] (p : LPoly K n) :
    Continuous (fun t : Fin n → UnitAddCircle => eval (toUnit ∘ t) p) :=
  (continuous_eval p).comp (continuous_pi (fun i => continuous_toUnit.comp (continuous_apply i)))

end LPoly

open LPoly AddMonoidAlgebra MeasureTheory
open scoped Real

variable {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K ℂ] [Algebra L ℂ]
variable {n : ℕ}

lemma malog_map_of_compatible (f : K →+ L) (hf : ∀ c, algebraMap L ℂ (f c) = algebraMap K ℂ c)
    (p : LPoly K n) : malog (p.map f) = malog p := by
  simp only [malog, eval_map_of_compatible f hf]

lemma malog_map [Algebra K L] [IsScalarTower K L ℂ] (p : LPoly K n) :
    malog (p.map (algebraMap K L).toAddMonoidHom) = malog p := by
  simp only [malog, eval_map]

lemma torusProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

attribute [local instance] torusProb

lemma malog_single (a : Fin n → ℤ) (c : K) :
    malog (single a c) = Real.log ‖algebraMap K ℂ c‖ := by
  simp [malog, eval_single, norm_mon_toUnit]

lemma cube_torus_measurePreserving {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun t : ι → ℝ => fun i => (t i : UnitAddCircle))
      (volume.restrict (Set.Icc 0 1)) volume := by
  change MeasurePreserving _ ((Measure.pi _).restrict _) _
  rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  apply measurePreserving_pi
  intro i
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  simpa using UnitAddCircle.measurePreserving_mk 0

lemma malog_eq_cube_integral (p : LPoly K n) :
    malog p = ∫ t : Fin n → ℝ in Set.Icc 0 1, Real.log ‖eval (fun i => toUnit (t i)) p‖ := by
  unfold malog
  rw [← cube_torus_measurePreserving.map_eq]
  exact integral_map cube_torus_measurePreserving.measurable.aemeasurable
    (continuous_torus_eval p).norm.measurable.log.aestronglyMeasurable

lemma LPoly.MalogRegular.cube {p : LPoly K n} (h : MalogRegular p) :
    (∀ᵐ t : Fin n → ℝ ∂volume.restrict (Set.Icc 0 1),
      eval (fun i => toUnit (t i)) p ≠ 0) ∧
    IntegrableOn (fun t : Fin n → ℝ =>
      Real.log ‖eval (fun i => toUnit (t i)) p‖) (Set.Icc 0 1) :=
  ⟨cube_torus_measurePreserving.quasiMeasurePreserving.ae h.1,
    (cube_torus_measurePreserving.integrable_comp h.2.1).mpr h.2⟩

lemma malog_mul {p q : LPoly K n} (hp : MalogRegular p) (hq : MalogRegular q) :
    malog (p*q) = malog p + malog q := by
  unfold malog
  rw [← integral_add hp.2 hq.2]
  apply integral_congr_ae
  filter_upwards [hp.1, hq.1] with t h₁ h₂
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]

lemma malog_single_mul (a : Fin n → ℤ) (p : LPoly K n) :
    malog (single a 1 * p) = malog p := by
  simp only [malog, map_mul, norm_mul, eval_single, map_one, one_mul, norm_mon_toUnit]

lemma malog_zero : malog (0 : LPoly K n) = 0 := by simp [malog]

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod
