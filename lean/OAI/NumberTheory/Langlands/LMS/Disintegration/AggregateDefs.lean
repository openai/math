module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Disintegrations of local metric systems

Paper 1, realization Q ("Aggregation", "Random laws").

`Disintegration S μ L` describes an identification of `S` with a closed subsystem
of an aggregation of the `L i` over a probability space `(Ω, μ)`. More directly,
it assigns representative random points to the points of `S`, preserving operations
almost surely, such that squared distances are recovered by integrating.

Probabilities are not assumed complete; we use measurability and preservation laws
almost everywhere. The representative maps need not be homomorphisms at each sample.
Each *countable* set of calculations is preserved simultaneously almost surely.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]

/-- See file-level documentation. -/
structure Disintegration (S : LMS C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → LMS C) where
  rep {A : Row C} (x : S A) (i : Ω) : L i A
  integrable_dist_sq {A} (x y : S A) : Integrable (fun i => dist (rep x i) (rep y i) ^ 2) μ
  integral_dist_sq {A} (x y : S A) : ∫ i, dist (rep x i) (rep y i) ^ 2 ∂μ = dist x y ^ 2
  rep_zero (A) : ∀ᵐ i ∂μ, rep (0 : S A) i = 0
  rep_shift {A} (x : S A) (t : ℝ) : ∀ᵐ i ∂μ, rep (shift x t) i = shift (rep x i) t
  rep_act {A B} (e : Row.Iso A B) (x : S A) :
    ∀ᵐ i ∂μ, rep (S.act e x) i = (L i).act e (rep x i)
  rep_sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    ∀ᵐ i ∂μ, rep (S.sum h x y) i = (L i).sum h (rep x i) (rep y i)
  rep_mul {A B} (x : S A) (y : S B) :
    ∀ᵐ i ∂μ, rep (S.mul x y) i = (L i).mul (rep x i) (rep y i)
  rep_sup {A} (x y : S A) : ∀ᵐ i ∂μ, rep (x ⊔ y) i = rep x i ⊔ rep y i
  rep_inf {A} (x y : S A) : ∀ᵐ i ∂μ, rep (x ⊓ y) i = rep x i ⊓ rep y i

namespace Disintegration

variable {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (d : Disintegration S μ L) {A B : Row C}

def Rel (x : S A) (f : (i : Ω) → L i A) : Prop :=
  ∀ᵐ i ∂μ, d.rep x i = f i

def Represents (f : (i : Ω) → L i A) : Prop :=
  ∃ x, d.Rel x f

theorem eq_iff_rep (x y : S A) : x = y ↔ ∀ᵐ i ∂μ, d.rep x i = d.rep y i := by
  refine ⟨by rintro rfl; simp, fun h => dist_eq_zero.mp <| sq_eq_zero_iff.mp ?_⟩
  rw [← d.integral_dist_sq]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [h] with i hi
  simp [hi]

theorem le_iff_rep (x y : S A) : x ≤ y ↔ ∀ᵐ i ∂μ, d.rep x i ≤ d.rep y i := by
  rw [← sup_eq_right, d.eq_iff_rep]
  refine eventually_congr ?_
  filter_upwards [d.rep_sup x y] with i hi
  rw [hi, sup_eq_right]

theorem rel_rep (x : S A) : d.Rel x (d.rep x) := Eventually.of_forall fun _ => rfl

theorem rel_zero (A) : d.Rel (0 : S A) (fun _ => 0) := d.rep_zero A

/-- Lift a family (intended for use under `d.Represents f`). -/
noncomputable def lift (f : (i : Ω) → L i A) : S A :=
  letI : Nonempty (S A) := ⟨0⟩
  Classical.epsilon (fun x => d.Rel x f)

variable {d} {x y : S A} {z : S B}
  {f g : (i : Ω) → L i A} {k : (i : Ω) → L i B}

theorem Represents.rel_lift (hf : d.Represents f) : d.Rel (d.lift f) f :=
  Classical.epsilon_spec hf

namespace Rel

theorem represents (hx : d.Rel x f) : d.Represents f := ⟨x, hx⟩

theorem eq_iff (hx : d.Rel x f) (hy : d.Rel y g) :
    x = y ↔ ∀ᵐ i ∂μ, f i = g i := by
  rw [d.eq_iff_rep]
  refine eventually_congr ?_
  filter_upwards [hx, hy] with i h₁ h₂
  rw [h₁, h₂]

theorem uniq (hx : d.Rel x f) (hy : d.Rel y f) : x = y :=
  (hx.eq_iff hy).mpr (Eventually.of_forall fun _ => rfl)

theorem lift_eq (hx : d.Rel x f) : d.lift f = x := hx.represents.rel_lift.uniq hx

theorem congr (hx : d.Rel x f) (h : ∀ᵐ i ∂μ, f i = g i) : d.Rel x g := by
  filter_upwards [hx, h] with i h₁ h₂ using h₁.trans h₂

theorem le_iff (hx : d.Rel x f) (hy : d.Rel y g) :
    x ≤ y ↔ ∀ᵐ i ∂μ, f i ≤ g i := by
  rw [d.le_iff_rep]
  refine eventually_congr ?_
  filter_upwards [hx, hy] with i h₁ h₂
  rw [h₁, h₂]

theorem integrable_dist_sq (hx : d.Rel x f) (hy : d.Rel y g) :
    Integrable (fun i => dist (f i) (g i) ^ 2) μ :=
  (d.integrable_dist_sq x y).congr (by
    filter_upwards [hx, hy] with i h₁ h₂
    rw [h₁, h₂])

theorem integral_dist_sq (hx : d.Rel x f) (hy : d.Rel y g) :
    ∫ i, dist (f i) (g i) ^ 2 ∂μ = dist x y ^ 2 := by
  rw [← d.integral_dist_sq]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy] with i h₁ h₂
  rw [h₁, h₂]

theorem act (hx : d.Rel x f) (e : Row.Iso A B) :
    d.Rel (S.act e x) (fun i => (L i).act e (f i)) := by
  filter_upwards [d.rep_act e x, hx] with i h h₁
  rw [h, h₁]

theorem shift (hx : d.Rel x f) (t : ℝ) :
    d.Rel (shift x t) (fun i => shift (f i) t) := by
  filter_upwards [d.rep_shift x t, hx] with i h h₁
  rw [h, h₁]

theorem sup (hx : d.Rel x f) (hy : d.Rel y g) :
    d.Rel (x ⊔ y) (fun i => f i ⊔ g i) := by
  filter_upwards [d.rep_sup x y, hx, hy] with i h h₁ h₂
  rw [h, h₁, h₂]

theorem inf (hx : d.Rel x f) (hy : d.Rel y g) :
    d.Rel (x ⊓ y) (fun i => f i ⊓ g i) := by
  filter_upwards [d.rep_inf x y, hx, hy] with i h h₁ h₂
  rw [h, h₁, h₂]

theorem mul (hx : d.Rel x f) (hz : d.Rel z k) :
    d.Rel (S.mul x z) (fun i => (L i).mul (f i) (k i)) := by
  filter_upwards [d.rep_mul x z, hx, hz] with i h h₁ h₂
  rw [h, h₁, h₂]

theorem sum (hx : d.Rel x f) (hz : d.Rel z k) (h : A.Same B) :
    d.Rel (S.sum h x z) (fun i => (L i).sum h (f i) (k i)) := by
  filter_upwards [d.rep_sum h x z, hx, hz] with i h' h₁ h₂
  rw [h', h₁, h₂]

end Rel
end Disintegration
end OAI.NumberTheory.Langlands.LMS
