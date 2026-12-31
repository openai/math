module

public import OAI.NumberTheory.Langlands.LMS.Relation

/-!
# Systems with continuous evaluations on a dense set of points

Application: local system of an arithmetic, evaluated at its place evaluations.
`s.Good x` means that our chosen representative `s.rep x` is suitable for
evaluation everywhere (a "continuous section"); on good points, we have exact
evaluation laws and continuity of evaluated rank and distance.

The sections are required to be complete for uniform convergence on samples.
In particular, suppose all scalar bounded points are good (as in the full
arithmetic). Then it suffices for goodness of x that the clipping errors should
tend to zero uniformly a.e.: full support means that distances between pairs of
clippings obey the corresponding bounds everywhere, so x is a uniform limit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- A disintegration equipped with a dense space of good sections.
Use with compact `Ω` and `μ` of full support. -/
structure Sections (S : LMS C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → LMS C) extends Disintegration S μ L where
  Good {A} (x : S A) : Prop
  dense (A) : Dense {x : S A | Good x}
  isLatticeRel : IsLatticeRel S L (fun _ x f => Good x ∧ rep x = f)
  continuous_rk {A} {x : S A} : Good x → Continuous (fun i => rk (rep x i))
  continuous_dist {A} {x y : S A} : Good x → Good y →
    Continuous (fun i => dist (rep x i) (rep y i))
  complete {A} (x : S A) : (∀ ε : ℝ, 0 < ε →
    ∃ y, Good y ∧ ∀ᵐ i ∂μ, dist (rep x i) (rep y i) ≤ ε) → Good x

/-- Bounded inputs for constructing sections. -/
structure SectionsInputs (S : LMS C) (μ : Measure Ω) (L : Ω → LMS C)
    (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) : Prop extends IsLatticeRel S L R where
  bounded {A x f} : R A x f → IsScalarBound 0 x
  dense (A) : Dense {x | ∃ f, R A x f}
  continuous_rk {A x f} : R A x f → Continuous (fun i => rk (f i))
  integral_rk {A x f} : R A x f → ∫ i, rk (f i) ∂μ = rk x

structure Sections.GeneratedBy {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → LMS C} (s : Sections S μ L)
    (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) : Prop where
  exact_on {A x f} : R A x f → s.Good x ∧ s.rep x = f
  approx {A} {x : S A} : s.Good x → ∀ ε : ℝ, 0 < ε →
    ∃ y f, R A y f ∧ dist x y ≤ ε ∧ ∀ i, dist (s.rep x i) (f i) ≤ ε

universe u v

class HaveSections : Prop where
  exists_sections {C : Ac.{max u v}} [Tensor C] [Rows C] {Ω : Type v}
      [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
      {L : Ω → LMS C} {R} (h : SectionsInputs S μ L R) :
    ∃ s : Sections S μ L, s.GeneratedBy R

export HaveSections (exists_sections)

namespace Sections

variable {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (s : Sections S μ L) {A B : Row C} {x y : S A} {z : S B}

def AllBounded : Prop :=
  ∀ ⦃A⦄ ⦃x : S A⦄, IsScalarBound 0 x → s.Good x

lemma good_zero (A) : s.Good (0 : S A) := (s.isLatticeRel.zero A).1

lemma rep_zero_exact (A) (i) : s.rep (0 : S A) i = 0 := congrFun (s.isLatticeRel.zero A).2 i

variable {s}

namespace Good

lemma rep_shift (hx : s.Good x) (r : ℝ) (i) :
    s.rep (shift x r) i = shift (s.rep x i) r :=
  congrFun (s.isLatticeRel.shift ⟨hx, rfl⟩ r).2 i

lemma shift (hx : s.Good x) (r : ℝ) :
    s.Good (shift x r) :=
  (s.isLatticeRel.shift ⟨hx, rfl⟩ r).1

lemma rep_act (hx : s.Good x) (e : Row.Iso A B) (i) :
    s.rep (S.act e x) i = (L i).act e (s.rep x i) :=
  congrFun (s.isLatticeRel.act e ⟨hx, rfl⟩).2 i

lemma act (hx : s.Good x) (e : Row.Iso A B) :
    s.Good (S.act e x) :=
  (s.isLatticeRel.act e ⟨hx, rfl⟩).1

lemma rep_sup (hx : s.Good x) (hy : s.Good y) (i) :
    s.rep (x ⊔ y) i = s.rep x i ⊔ s.rep y i :=
  congrFun (s.isLatticeRel.sup ⟨hx, rfl⟩ ⟨hy, rfl⟩).2 i

lemma sup (hx : s.Good x) (hy : s.Good y) :
    s.Good (x ⊔ y) :=
  (s.isLatticeRel.sup ⟨hx, rfl⟩ ⟨hy, rfl⟩).1

lemma rep_inf (hx : s.Good x) (hy : s.Good y) (i) :
    s.rep (x ⊓ y) i = s.rep x i ⊓ s.rep y i :=
  congrFun (s.isLatticeRel.inf ⟨hx, rfl⟩ ⟨hy, rfl⟩).2 i

lemma inf (hx : s.Good x) (hy : s.Good y) :
    s.Good (x ⊓ y) :=
  (s.isLatticeRel.inf ⟨hx, rfl⟩ ⟨hy, rfl⟩).1

lemma rep_sum (hx : s.Good x) (hz : s.Good z) (h : A.Same B) (i) :
    s.rep (S.sum h x z) i = (L i).sum h (s.rep x i) (s.rep z i) :=
  congrFun (s.isLatticeRel.sum h ⟨hx, rfl⟩ ⟨hz, rfl⟩).2 i

lemma sum (hx : s.Good x) (hz : s.Good z) (h : A.Same B) :
    s.Good (S.sum h x z) :=
  (s.isLatticeRel.sum h ⟨hx, rfl⟩ ⟨hz, rfl⟩).1

lemma rep_mul (hx : s.Good x) (hz : s.Good z) (i) :
    s.rep (S.mul x z) i = (L i).mul (s.rep x i) (s.rep z i) :=
  congrFun (s.isLatticeRel.mul ⟨hx, rfl⟩ ⟨hz, rfl⟩).2 i

lemma mul (hx : s.Good x) (hz : s.Good z) :
    s.Good (S.mul x z) :=
  (s.isLatticeRel.mul ⟨hx, rfl⟩ ⟨hz, rfl⟩).1

lemma le (hx : s.Good x) (hy : s.Good y) (h : x ≤ y) (i) :
    s.rep x i ≤ s.rep y i := by
  rw [← sup_eq_right, ← hx.rep_sup hy, sup_eq_right.mpr h]

end Good

variable (s) in
lemma continuous_gap (hx : s.Good x) (hy : s.Good y) :
    Continuous (fun i => gap (s.rep x i) (s.rep y i)) := by
  simp_rw [gap, ← hx.rep_inf hy]
  exact (s.continuous_rk hx).sub (s.continuous_rk (hx.inf hy))

end Sections

end OAI.NumberTheory.Langlands.LMS
