module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Slice
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Cost of simultaneous root equations

All the estimates of `Costs` with polynomial losses in q.
Neither number of variables nor number of equations has
to stay fixed for degree and size of the principal open D.
Control the derivative resultant's unit-disk sup via IX bitrd0.

This builds on the proof of the return bounds. Based on and using
modified snippets of OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Slice, Arith.AlgHeight,
BallsProof.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MvPolynomial Real Arith

variable {σ ι : Type} {idx : σ → ι} {e : Equations idx} {q : ℝ}

public lemma SizeBound.intMv {P : MvPolynomial σ ℤ} (h : SizeBound q P) : IntMvSize q q P :=
  ⟨h.1, h.2.weaken (sub_le_self _ (Nat.cast_nonneg _))⟩

public lemma size_of_intMv {P : MvPolynomial σ ℤ} (h : IntMvSize q q P) : SizeBound (2*q) P := by
  have hp := (Nat.cast_nonneg _).trans h.1
  exact ⟨h.1.trans (by linarith), CoeffBound.weaken h.2 (by linarith [h.1])⟩

namespace Equations

open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

lemma as_rd (e : Equations idx) (i : ι) :
    e.res i = Uni.rd (e.univar i) (e.deg i) := by
  rw [res, Polynomial.natDegree_derivative, Uni.rd, deg]

public lemma Fresh.ne_D [Fintype ι] (h : e.Fresh) : e.D ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hi : Irreducible (e.univar i) :=
    (MulEquiv.irreducible_iff (f := optionEquivLeft ℤ σ)).mpr (h i).1
  rw [as_rd]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero) (Uni.ne_rd hi (h i).2.ne')

lemma low_deg (e : Equations idx) (i : ι) : e.deg i ≤ (e.P i).totalDegree := by
  rw [deg, univar, natDegree_optionEquivLeft]
  exact degreeOf_le_totalDegree ..

public lemma Bounded.low_deg (h : e.Bounded q) (i : ι) : (e.deg i : ℝ) ≤ q :=
  (Nat.cast_le.mpr (e.low_deg i)).trans (h i).1

lemma low_total (e : Equations idx) (i : ι) (n : ℕ) :
    ((e.univar i).coeff n).totalDegree ≤ (e.P i).totalDegree :=
  totalDegree_coeff_optionEquivLeft_le ..

lemma part_degree (h : e.Bounded q) (hq : 10 ≤ q) (i : ι) :
    ((e.lead i * e.res i).totalDegree : ℝ) ≤ q^3 := by
  refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans
    (Nat.add_le_add (e.low_total i _) (degree_resultant (b := (e.P i).totalDegree)
      (e.low_total i) ?_ _ _)))).trans ?_
  · intro j
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    rw [← map_natCast (C (σ := σ) (R := ℤ))]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, add_zero]
    exact e.low_total i _
  · rw [Polynomial.natDegree_derivative]
    scl only [hq, (h i).1, (show (e.univar i).natDegree ≤ _ from e.low_deg i)]

variable [Fintype σ]

lemma part_small (h : e.Bounded q) (hq : 10 ≤ q) (n : (Nat.card σ : ℝ) ≤ q) (i : ι) :
    OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic (e.lead i * e.res i) (q^6) := by
  have small : OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic (e.P i) (q^3) := by
    refine (small_of_coeff (a := 2*q) (fun m => ?_)).mono ?_
    · rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs]
      exact ((h i).intMv.2 m).trans (by scl only [hq])
    · rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
      scl only [n,hq,(h i).1]
  intro A ha
  have bound : Uni.Bound (e.poly i A) 0 (q^3) := by
    intro z hz
    rw [eval_poly, value]
    exact small (fun j => Option.elim j z A) (disc_zero.mpr (fun
      | none => hz
      | some j => disc_zero.mp ha j))
  change ‖(aeval A).toRingHom (e.lead i * e.res i)‖ ≤ _
  have lead : ‖(aeval A).toRingHom (e.lead i)‖ ≤ bit(q^3) := by
    simpa only [poly, Polynomial.coeff_map, zero_mul, sub_zero]
      using! bound.coeff (e.deg i)
  rw [map_mul, as_rd, Uni.map_rd]
  exact up (bitmul lead (Uni.bitrd0 (e.deg i) (by positivity) bound))
    (by scl only [hq,h.low_deg i])

variable [Fintype ι]

public lemma Bounded.size_D (h : e.Bounded q) (hq : 10 ≤ q)
    (n : (Nat.card σ : ℝ) ≤ q) (m : (Nat.card ι : ℝ) ≤ q) :
    SizeBound (q^8) e.D := by
  have deg : (e.D.totalDegree : ℝ) ≤ q^4 := by
    refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => part_degree h hq i)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    scl only [hq,m]
  have small : OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic e.D (q^7) := by
    intro A ha
    rw [D, map_prod]
    refine up (bitprod_const (fun i _ => part_small h hq n i _ ha)) ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    scl only [hq,m]
  refine ⟨deg.trans (by scl only [hq]), fun i => ?_⟩
  have hi := small.coeff i
  rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at hi
  exact hi.trans (by scl only [hq,deg])

lemma paid (h : e.Bounded q) (hq : 10 ≤ q)
    (n : (Nat.card σ : ℝ) ≤ q) (m : (Nat.card ι : ℝ) ≤ q) :
    e.Costs (q^(8 + Nat.card ι)) where
  bounded := h.weaken (by scl only [hq])
  bound_D := (h.size_D hq n m).weaken (by scl only [hq])
  degree := by
    rw [degree, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h.low_deg i)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    scl only [hq]
  height {L} _ _ {A b} hb := by
    have single (i : ι) : height (b i) ≤ log 2 +
        (q * affineHeight A + q + Nat.card σ * log (1 + q)) := by
      refine (root_bounds (hb.good.poly_ne i) (fun _ => Algebra.IsAlgebraic.isAlgebraic _)
        (by rw [Polynomial.IsRoot.def, eval_poly, hb.value])).2.2.trans ?_
      refine add_le_add le_rfl ((projectiveHeight_le_affineHeight _).trans ?_)
      rw [show (e.poly i A).coeff = (fun j => aeval A ((e.univar i).coeff j)) from
        _root_.funext fun _ => Polynomial.coeff_map ..]
      exact height_polys (by positivity) (by positivity) _
        (fun j => ((h i).intMv.optionCoeff j).1) (fun j => ((h i).intMv.optionCoeff j).2) A
    have joint := (affineHeight_le_sum b).trans (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => single i))
    rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at joint
    scl only [hq,n,m,joint,affineHeight_nonneg A]

end Equations

public theorem Costs.of_prerequisites : Costs := by
  intro σ _ ι _ idx
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt
    (max (10:ℝ) (max (Nat.card σ : ℝ) (Nat.card ι : ℝ))) one_lt_two
  refine ⟨(N+1) * (8 + Nat.card ι), fun q hq e he => ?_⟩
  obtain ⟨h,n,m⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp
    (le_trans hN.le (by scl only [hq] : (2 : ℝ)^N ≤ q^(N+1)))
  rw [pow_mul]
  exact Equations.paid (he.weaken (by scl only [hq])) h n m

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
