module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Getting the signal out of a leading peg

For two marks of order ≥d with difference of exact order d,
these extraction functions recover at 0 their two coefficients
of degree d respectively, even through nudges (loosest allowance).
We use that the gap of the extracted signals is a unit at t=0,
defining the open Kindled locus; and that even globally the peg
divides both nudged marks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Polynomial

namespace Shape.Rattle.Spark

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {C D : R.Alg}

def subCount (d : ℕ) : Option ℕ+ → Option ℕ+
  | none => none
  | some n => if h : d < n.val then some ⟨n.val - d,by omega⟩ else none

def cutPow (q : R.k[X]) (d : ℕ) : R.k[X] :=
  Classical.epsilon (fun b => q = X^d * b)

def lead (A : Ordnance S) (d : ℕ) (t : R.Coord C) (e : S.inputs C) (j : S.Panel) : R.Coord C :=
  aeval t (cutPow (A.T.q j) d) + R.relaxed 0 t (subCount d (A.N j)) * e j

/-- First mark, divided by t^d. -/
def preLead (o : r.Spark A) (z : r.Hot) (t : R.Coord C) (e : S.inputs C) : R.Coord C :=
  lead A (o.order z.i) t e (r.left z.h)

/-- Second mark, divided by t^d. -/
def postLead (o : r.Spark A) (z : r.Hot) (t : R.Coord C) (e : S.inputs C) : R.Coord C :=
  lead A (o.order z.i) t e (r.right z.h)

variable (o : r.Spark A) (z : r.Hot) (t : R.Coord C) (e : S.inputs C)

def peg : R.Coord C := t ^ o.order z.i

def chink : R.Coord C := o.postLead z t e - o.preLead z t e

lemma map_peg (f : C ⟶ D) :
    R.line.map f (o.peg z t) = o.peg z (R.line.map f t) :=
  map_pow (core.map R.p f).hom ..

private lemma map_lead (A : Ordnance S) (d) (f : C ⟶ D) (j) :
    R.line.map f (lead A d t e j) =
      lead A d (R.line.map f t) (S.inputs.map f e) j := by
  unfold lead
  change (core.map R.p f).hom _ = _
  rw [map_add,map_mul,← aeval_algHom_apply, ← R.map_relaxed]
  rfl

lemma map_preLead (f : C ⟶ D) :
    R.line.map f (o.preLead z t e) = o.preLead z (R.line.map f t) (S.inputs.map f e) :=
  map_lead ..

lemma map_postLead (f : C ⟶ D) :
    R.line.map f (o.postLead z t e) = o.postLead z (R.line.map f t) (S.inputs.map f e) :=
  map_lead ..

lemma map_chink (f : C ⟶ D) :
    R.line.map f (o.chink z t e) = o.chink z (R.line.map f t) (S.inputs.map f e) := by
  erw [chink, chink, ← map_postLead, ← map_preLead]
  exact map_sub (core.map R.p f).hom ..

private lemma lead_zero {d j} (hq : X ^ d ∣ A.T.q j) :
    lead A d 0 e j = algebraMap _ _ ((A.T.q j).coeff d) := by
  rw [lead,R.relaxed_zero,zero_mul,add_zero]
  have g : A.T.q j = X ^ d * cutPow (A.T.q j) d := Classical.epsilon_spec hq
  conv_rhs => rw [g,coeff_X_pow_mul', ite_eq_left le_rfl,Nat.sub_self]
  exact eval₂_at_zero _

private lemma lead_eq {d j} (hq : X ^ d ∣ A.T.q j)
    (lt : ∀ n, A.N j = some n → d < n.val) :
    t ^ d * lead A d t e j = A.T.nudge A.N 0 t e j := by
  rw [lead,mul_add,← mul_assoc]
  change _ = aeval t (A.T.q j) + _
  have g : A.T.q j = X ^ d * cutPow (A.T.q j) d := Classical.epsilon_spec hq
  conv_rhs => rw [g,map_mul,map_pow,aeval_X]
  suffices t ^ d * R.relaxed 0 t (subCount d (A.N j)) = R.relaxed 0 t (A.N j) by rw [this]
  cases h : A.N j with
  | none => exact mul_zero _
  | some n =>
    have hnd := lt n h
    rw [subCount,dite_eq_left hnd]
    simp only [Ground.relaxed,PNat.mk_coe, zero_add,pow_one]
    have ht := R.margin_pow 0 t
    simp only [zero_add,pow_one] at ht
    rw (occs := .pos [1]) [← ht]
    rw [← pow_mul, ← pow_add]
    have hp : 0 < R.p := (Fact.out : R.p.Prime).pos
    have : 0 < R.p * (n.val - d) := Nat.mul_pos hp (by omega)
    rw [← Nat.add_sub_assoc this,← Nat.mul_add]
    rw [show d + (n.val - d) = n.val by omega]

variable {o}

lemma Valid.chink_unit (h : o.Valid) :
    IsUnit (o.chink z 0 e) := by
  rw [chink, preLead, postLead, lead_zero _ (h.dvd_left _ _ z.h), lead_zero _ (h.dvd_right _ _ z.h),
    ← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.ne _ _ z.h).symm)).map _

lemma Valid.preLead_eq (h : o.Valid) :
    o.peg z t * o.preLead z t e = A.T.nudge A.N 0 t e (r.left z.h) :=
  lead_eq t e (h.dvd_left _ _ _) (h.lt_left _ _ _)

lemma Valid.postLead_eq (h : o.Valid) :
    o.peg z t * o.postLead z t e = A.T.nudge A.N 0 t e (r.right z.h) :=
  lead_eq t e (h.dvd_right _ _ _) (h.lt_right _ _ _)

/-- The gap unit conditions we maintain on charts, away from a locus
which misses t = 0. -/
def Kindled (o : r.Spark A) (t : R.Coord C) (e : S.inputs C) : Prop :=
  ∀ z, IsUnit (o.chink z t e)

lemma Kindled.map {t : R.Coord C} {e : S.inputs C} (h : o.Kindled t e) (f : C ⟶ D) :
    o.Kindled (R.line.map f t) (S.inputs.map f e) := by
  intro z
  rw [← map_chink]
  exact (h z).map (core.map R.p f).hom

lemma Valid.kindled_zero (h : o.Valid) : o.Kindled 0 e := fun z => h.chink_unit z _

lemma Valid.kindled_of_local (h : o.Valid) (f : C ⟶ D) [IsLocalHom f.hom]
    (ht : R.line.map f t = (0 : R.Coord D)) :
    o.Kindled t e := by
  intro z
  apply core.isUnit_of_proj R.p
  apply isUnit_of_map_unit f.hom
  change IsUnit ((core.proj R.p C ≫ f) _)
  rw [← core.map_proj]
  change IsUnit (core.proj R.p D (R.line.map f _))
  rw [map_chink, ht]
  exact (h.chink_unit z _).map (core.proj R.p D).hom

lemma Valid.assoc (h : o.Valid) (k : o.Kindled t e) :
    Associated (o.peg z t)
      (A.T.nudge A.N 0 t e (r.right z.h) - A.T.nudge A.N 0 t e (r.left z.h)) := by
  rw [← h.preLead_eq, ← h.postLead_eq, ← mul_sub]
  exact ⟨(k z).unit, rfl⟩

lemma peg_reg (o : r.Spark A) (h : IsRegular t) : IsRegular (o.peg z t) :=
  h.pow _

lemma Valid.dvd_peg (h : o.Valid) : t ∣ o.peg z t :=
  dvd_pow_self t (h.pos _ _ z.h).ne'

end Shape.Rattle.Spark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
