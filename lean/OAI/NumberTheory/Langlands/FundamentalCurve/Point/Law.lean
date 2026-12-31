module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.PointReading
public import OAI.NumberTheory.Langlands.RepresentSylv
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Numerical point laws

Closed conditions on values on coherent objects. We use them as an intermediate criterion
in place of direct constructions via Serre quotients (cf. fc:orb:space, fc:stack:probe,
fc:orb:lex).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace Point

variable {R : Arith}

/-- Kernel rank inferred from object values. -/
def nullity (a : R.C → ℝ) {X Y : R.C} (f : Mor X Y) : ℝ :=
  a X - rkArrow a f

/-- Conditions on object values expected from any right exact functor to a measured category
respecting bundle ranks, without reference to tensor products. -/
structure ProbeLaw (a : R.C → ℝ) : Prop where
  bundle (X : R.C) [IsBundle X] : a X = R.rk X
  sylv : IsSylv (rkArrow a)
  epic {X Y : R.C} (f : Mor X Y) : f.Epic → rkArrow a f = a Y
  right {X Y Z : R.C} (f : Mor X Y) (g : Mor Y Z) :
    ExactA f g → g.Epic → rkArrow a f = a Y - a Z

/-- Numerical law we use to recognize points: in addition to probe laws we require
multiplicativity of object ranks on tensors, and independence of kernels in the two
positions. -/
structure Law (a : R.C → ℝ) : Prop extends ProbeLaw a where
  mul (X Y : R.C) : a (X ⊗ₒ Y) = a X * a Y
  joint {X Y X' Y' : R.C} (f : Mor X X') (g : Mor Y Y') :
    nullity a (bip.lift (f ▷ₐ Y) (X ◁ₐ g)) = nullity a f * nullity a g

open Set Filter Topology

variable {a : R.C → ℝ} {X Y : R.C}

namespace ProbeLaw
variable (ha : ProbeLaw a)
include ha

theorem id (X : R.C) : rkArrow a (aid X) = a X :=
  ha.epic _ fun x => ⟨x,Mor.aid_apply x⟩

theorem nonneg (X : R.C) : 0 ≤ a X :=
  ha.id X ▸ ha.sylv.nonneg _

theorem le_of_epic (f : Mor X Y) (hf : f.Epic) : a Y ≤ a X := by
  simpa only [ha.id, ha.epic f hf] using ha.sylv.le_src f

end ProbeLaw

variable {I : Type*} {F : Filter I} [NeBot F] {b : I → R.C → ℝ}

theorem ProbeLaw.limit (h : ∀ X, Tendsto (fun i => b i X) F (𝓝 (a X)))
    (e : ∀ᶠ i in F, ProbeLaw (b i)) : ProbeLaw a := by
  have ar {X Y : R.C} (f : Mor X Y) :
      Tendsto (fun i => rkArrow (b i) f) F (𝓝 (rkArrow a f)) :=
    (h Y).sub (h _)
  refine ⟨?_, ⟨?_,?_,?_,?_,?_⟩, ?_,?_⟩
  · intro X _
    exact tendsto_nhds_unique_of_eventuallyEq (h X) tendsto_const_nhds (e.mono fun _ g => g.bundle X)
  · intro X Y
    exact tendsto_nhds_unique_of_eventuallyEq (ar _) tendsto_const_nhds
      (e.mono fun _ g => g.sylv.zero X Y)
  · intro _ _ _ f g
    exact le_of_tendsto_of_tendsto (ar _) (ar f) (e.mono fun _ w => w.sylv.seq_left f g)
  · intro _ _ _ f g
    exact le_of_tendsto_of_tendsto (ar _) (ar g) (e.mono fun _ w => w.sylv.seq_right f g)
  · intro _ _ _ _ f g
    exact tendsto_nhds_unique_of_eventuallyEq (ar _) ((ar f).add (ar g))
      (e.mono fun _ w => w.sylv.diag f g)
  · intro _ _ _ _ f t g
    exact le_of_tendsto_of_tendsto ((ar f).add (ar g)) (ar _)
      (e.mono fun _ w => w.sylv.upper f t g)

  · intro _ Y f hf
    exact tendsto_nhds_unique_of_eventuallyEq (ar f) (h Y) (e.mono fun _ w => w.epic f hf)
  · intro _ Y Z f g u v
    exact tendsto_nhds_unique_of_eventuallyEq (ar f) ((h Y).sub (h Z))
      (e.mono fun _ w => w.right f g u v)

theorem Law.limit (h : ∀ X, Tendsto (fun i => b i X) F (𝓝 (a X)))
    (e : ∀ᶠ i in F, Law (b i)) : Law a := by
  refine ⟨ProbeLaw.limit h (e.mono fun _ w => w.toProbeLaw), ?_, ?_⟩
  · intro X Y
    exact tendsto_nhds_unique_of_eventuallyEq (h _) ((h X).mul (h Y))
      (e.mono fun _ w => w.mul X Y)
  · have k {X Y : R.C} (f : Mor X Y) :
        Tendsto (fun i => nullity (b i) f) F (𝓝 (nullity a f)) :=
      (h X).sub ((h Y).sub (h _))
    intro _ _ _ _ f g
    exact tendsto_nhds_unique_of_eventuallyEq (k _) ((k f).mul (k g))
      (e.mono fun _ w => w.joint f g)

variable (R)

theorem ProbeLaw.closed : IsClosed {a : R.C → ℝ | ProbeLaw a} := by
  rw [isClosed_iff_forall_filter]
  intro a F _ e h
  exact ProbeLaw.limit (tendsto_pi_nhds.mp (tendsto_id'.mpr h)) (le_principal_iff.mp e)

theorem Law.closed : IsClosed {a : R.C → ℝ | Law a} := by
  rw [isClosed_iff_forall_filter]
  intro a F _ e h
  exact Law.limit (tendsto_pi_nhds.mp (tendsto_id'.mpr h)) (le_principal_iff.mp e)

theorem ProbeLaw.compact : IsCompact {a : R.C → ℝ | ProbeLaw a} := by
  choose C p h using R.cover'
  have box : IsCompact {a : R.C → ℝ | ∀ X, a X ∈ Icc 0 (R.rk (C X))} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine box.of_isClosed_subset (closed R) ?_
  intro a ha X
  change ProbeLaw a at ha
  have : IsBundle (C X) := ⟨(h X).1⟩
  exact ⟨ha.nonneg X, (ha.le_of_epic (p X) (h X).2).trans_eq (ha.bundle (C X))⟩

theorem Law.compact : IsCompact {a : R.C → ℝ | Law a} :=
  (ProbeLaw.compact R).of_isClosed_subset (closed R) fun _ h => h.1

end Point
end OAI.NumberTheory.Langlands.FundamentalCurve
