module

public import OAI.NumberTheory.Langlands.Near.Samples
public import OAI.NumberTheory.Langlands.NearDisc.NearCore
public import Mathlib.Topology.Instances.Matrix

/-!
# Twisted samples on a disc

Basic data to formulate the inner interpolation problem.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open AlgebraicGeometry.Langlands

open NearDisc

variable (p : ℕ) [Fact p.Prime]

/-- Disc coordinate. -/
def coord : Row (D p) (Cp p) :=
  Row.of Subtype.val (fun x => (mem_unitBall _).mp x.property)

@[simp] lemma coord_apply (x : D p) : coord p x = (x : Cp p) := rfl

/-- Analytic scalars, as uniform closure of polynomials on points. -/
def analytic : Scalars (D p) (Cp p) :=
  (Algebra.adjoin _ {coord p}).topologicalClosure

lemma closed_analytic : IsClosed (analytic p : Set (Row (D p) (Cp p))) :=
  Subalgebra.isClosed_topologicalClosure _

lemma coord_mem : coord p ∈ analytic p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin rfl)

variable {p}

lemma analytic_induction {P : Row (D p) (Cp p) → Prop} {a} (ha : a ∈ analytic p)
    (closed : IsClosed {f | P f})
    (constant : ∀ c, P (algebraMap (Cp p) _ c))
    (coord : P (coord p))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) :
    P a := by
  let A : Scalars (D p) (Cp p) :=
    { carrier := {f | P f}
      algebraMap_mem' := constant
      add_mem' := add _ _
      mul_mem' := mul _ _ }
  have : analytic p ≤ A := Subalgebra.topologicalClosure_minimal
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr coord)) closed
  exact this ha

lemma analytic_pull (q : D p → D p)
    (hq : Row.pull q (coord p) ∈ analytic p)
    {a} (ha : a ∈ analytic p) :
    Row.pull q a ∈ analytic p := by
  refine analytic_induction (P := fun x => Row.pull q x ∈ analytic p) ha
    ((closed_analytic p).preimage (Row.continuous_pull q))
    (fun c => (analytic p).algebraMap_mem c) hq ?_ ?_
  · exact fun _ _ h k => (analytic p).add_mem h k
  · exact fun _ _ h k => (analytic p).mul_mem h k

/-- Strict series as functions. -/
def reading : Series p →ₐ[Cp p] Row (D p) (Cp p) where
  toFun f := Row.of _ (fun x => norm_eval x f)
  map_one' := Row.ext (fun x => map_one (eval x))
  map_zero' := Row.ext (fun x => map_zero (eval x))
  map_add' _ _ := Row.ext (fun x => map_add (eval x) _ _)
  map_mul' _ _ := Row.ext (fun x => map_mul (eval x) _ _)
  commutes' _ := Row.ext (fun x => (eval x).commutes _)

lemma continuous_reading (p : ℕ) [Fact p.Prime] : Continuous (reading (p:=p)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by
    rw [one_mul]; exact Row.bound' fun x => norm_eval x f

@[simp] lemma reading_X : reading (TateAlg.X ()) = coord p := Row.ext eval_X

lemma reading_mem (f : Series p) : reading f ∈ analytic p := by
  refine TateAlg.denseRange_ofPoly.induction_on f
    ((closed_analytic p).preimage (continuous_reading p)) ?_
  intro g
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [TateAlg.ofPoly_C, AlgHom.commutes]
    exact (analytic p).algebraMap_mem _
  | add _ _ h k =>
    rw [map_add,map_add]
    exact (analytic p).add_mem h k
  | mul_X _ i h =>
    rw [map_mul,map_mul]
    apply (analytic p).mul_mem h
    change reading (TateAlg.X ()) ∈ analytic p
    rw [reading_X]
    exact coord_mem _

/-- Pullback under a map of spaces covering g (the result has coefficients
acted on by the *inverse* of g). -/
def twistRow {X : Type} (g : Gp p) (m : X → X) :=
  Row.act m (MulSemiringAction.toRingHom (Gp p) (Cp p) g⁻¹)
    (fun x => (norm_gal g⁻¹ x).le)

lemma analytic_twist (g : Gp p) {a} (ha : a ∈ analytic p) :
    twistRow g (g • ·) a ∈ analytic p := by
  refine analytic_induction (P := fun x => twistRow g (g • ·) x ∈ analytic p) ha
    ((closed_analytic p).preimage (Row.continuous_act ..)) ?_ ?_ ?_ ?_
  · exact fun c => (analytic p).algebraMap_mem (g⁻¹ • c)
  · have : twistRow g (g • ·) (coord p) = coord p :=
      Row.ext fun x => inv_smul_smul g (x : Cp p)
    exact this.symm ▸ coord_mem p
  · exact fun _ _ h k => by rw [map_add]; exact (analytic p).add_mem h k
  · exact fun _ _ h k => by rw [map_mul]; exact (analytic p).mul_mem h k

abbrev DiskSamples (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [TopologicalSpace H] :=
  Samples (analytic p) H

variable {H : Type} [Group H] [TopologicalSpace H]

/-- Twisted disc data. A sample system with group of matrices H. The
cocycle c acts on the fibers, corrected for right multiplication so that
the unit over the center is fixed. Samples are stable for this action
(with Galois acting on coefficients).

The action need not vary continuously; samples are actual functions. -/
structure Twist (G : Subgroup (Gp p)) (ℓ n : ℕ) [Fact ℓ.Prime]
    (H : Type) [Group H] [TopologicalSpace H] where
  S : DiskSamples p H
  rho : H →* (Mat n ℚ_[ℓ])ˣ
  inj : Function.Injective rho
  cont : Continuous (fun h => (rho h).val)
  c : G → D p → (Mat n ℚ_[ℓ])ˣ
  cocycle (g h : G) (x : D p) : c (g*h) x = c g (h • x) * c h x
  ride : G → D p → H → H
  ride_eq (g : G) (x : D p) (k : H) :
    rho (ride g x k) = c g x * rho k * (c g 0)⁻¹
  stable (g : G) {f} : f ∈ S.A →
    twistRow g.val (fun t => (g • t.1, ride g t.1 t.2)) f ∈ S.A

namespace Twist

variable {G : Subgroup (Gp p)} {ℓ n : ℕ} [Fact ℓ.Prime] (W : Twist G ℓ n H)

def act (g : G) (t : D p × H) : D p × H :=
  (g • t.1, W.ride g t.1 t.2)

@[simp] lemma c_one (x : D p) : W.c 1 x = 1 := by
  apply mul_left_cancel (a := W.c 1 x)
  simpa only [one_smul,one_mul,mul_one] using (W.cocycle 1 1 x).symm

@[simp] lemma ride_one (x : D p) (k : H) : W.ride 1 x k = k :=
  W.inj (by simp [W.ride_eq])

lemma ride_mul (g h : G) (x : D p) (k : H) :
    W.ride (g*h) x k = W.ride g (h • x) (W.ride h x k) :=
  W.inj (by simp [W.ride_eq, W.cocycle, mul_assoc])

@[simp] lemma ride_origin (g : G) : W.ride g 0 1 = 1 :=
  W.inj (by simp [W.ride_eq])

@[simp] lemma act_one (t : D p × H) : W.act 1 t = t := by simp [act]

lemma act_mul (g h : G) (t : D p × H) : W.act (g*h) t = W.act g (W.act h t) := by
  simp only [act, mul_smul, ride_mul]

@[simp] lemma act_origin (g : G) : W.act g (0,1) = (0,1) := by simp [act]

end Twist

/-- Inner interpolation targets. -/
def Away : Prop :=
  ∀ {p ℓ n : ℕ} [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p →
  ∀ {G : Subgroup (Gp p)}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (W : Twist G ℓ n H),
    MatchesAway G (fun g x => (W.c g x).val)

def Here [PeriodRings] : Prop :=
  ∀ {p n : ℕ} [Fact p.Prime] {G : Subgroup (Gp p)}, IsOpen (G : Set (Gp p)) →
  ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (W : Twist G p n H),
    MatchesHere G (fun g x => (W.c g x).val)

end OAI.NumberTheory.Langlands.Near
