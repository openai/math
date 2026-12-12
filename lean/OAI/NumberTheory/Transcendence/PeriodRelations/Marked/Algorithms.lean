module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Realization
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Format
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Basic

/-!
# First PT API

`PointPT`: fixed-coordinate evaluation, assembly, and tame tests.

`PTCore`: given basic systems, one can also access the field and
index type; construct new basic systems by the tensor operations and
base change. Also recovering basic data at an external input
(stratum selection included).

Nonalgorithmic: use `Core` for the realization guarantees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Polytime AlgebraicGeometry MumfordTate

section
variable [Core] {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n] {Y : MumfordTate.Sys K n}

theorem basic_geometric {r} (h : (Basic Y).solves r) :
    MumfordTate.Geometric Deep.comparisonPP K Y := by
  obtain ⟨B,T,t,rfl,_⟩ := h
  exact (Core.sound T).geometric t

theorem basic_stable {r} (h : (Basic Y).solves r) :
    LatticeStable Y := by
  obtain ⟨B,T,t,rfl,_⟩ := h
  exact (Core.sound T).stable t

theorem Format.Input.geometric {F : Format} (p : F.Input K) :
    MumfordTate.Geometric Deep.comparisonPP K p.sys :=
  (Core.sound _).geometric _

theorem Format.Input.stable {F : Format} (p : F.Input K) :
    LatticeStable p.sys :=
  (Core.sound _).stable _

end

/-- "Input is a point." Use this for the geometric uniformity
with all family data frozen (so `A` usually fixed). -/
abbrev AtPoint {s : Shape} (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (task : (K : IntermediateField ℚ ℂ) → [NumberField K] → (A →+* K) → PTask s) :
    PTask (wₚ ⇒ₚ s) :=
  ALLP (K : IntermediateField ℚ ℂ) [NumberField K] (t : A →+* K),
    Dot t ⟶ₚ task K t

def complexPoint {A : Type} [CommRing A] {K : IntermediateField ℚ ℂ} (t : A →+* K) :
    (Sp A).pt ℂ :=
  Sp.pt ((algebraMap K ℂ).comp t)

class PointPT : Prop where
  eval {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] :
    CanPT (AtPoint A fun _ _ t =>
      ALLP a, Static a ⟶ₚ Get (t a))
  comp {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      {B : Type} [CommRing B] [Algebra ℚ B] [Algebra.FiniteType ℚ B]
      (u : A →+* B) :
    CanPT (AtPoint B fun _ _ t => Dot (t.comp u))
  of_coords {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      {d : ℕ} (x : Fin d → A)
      (h : Function.Injective (fun u : A →+* ℂ => u ∘ x)) :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K] (t : A →+* K),
      Get K ⟶ₚ Get (fun i => t (x i)) ⟶ₚ Dot t)
  step {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      {α : Type} (f : (Sp A).pt ℂ → α) (h : Tame.Step f) :
    CanPT (AtPoint A fun _ _ t => Static (f (complexPoint t)))
  stepHigh {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      {α : Type 1} (f : (Sp A).pt ℂ → α) (h : Tame.Step f) :
    CanPT (AtPoint A fun _ _ t => StaticHigh (f (complexPoint t)))
  sa {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      (f : (Sp A).pt ℂ → ℂ) (h : Geo.SA ∅ f) :
    CanPT (AtPoint A fun _ _ t => Get (f (complexPoint t)))

/-- Combine with `Core` for nonalgorithmic guarantees, e.g.
`basic_geometric h.proof` for PT-algorithm hypothesis `h`. -/
class PTCore : Prop where
  access :
    CanPT (ALLP (K : IntermediateField ℚ ℂ)
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n),
      Basic Y ⟶ₚ (StaticHigh n ∧ₚ Get K))
  eval :
    CanPT (ALLP (K : IntermediateField ℚ ℂ)
      (n : Type) [DecidableEq n] [Fintype n]
      (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
      (T : Template A n) (t : A →+* K),
      StaticHigh n ⟶ₚ StaticHigh (BaseQ.of A) ⟶ₚ StaticHigh T ⟶ₚ
        Dot t ⟶ₚ Basic (T.eval t))
  tate :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K],
      Get K ⟶ₚ Basic (MumfordTate.tateSys.base (show _ ≤ K from bot_le)))
  trivial :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n],
      Get K ⟶ₚ StaticHigh n ⟶ₚ Basic (Groups.RSys.trivialSys K _ n))
  dual :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n),
      Basic Y ⟶ₚ Basic Y.dual)
  sum :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n)
      (m : Type) [DecidableEq m] [Fintype m] (Z : MumfordTate.Sys K m),
      Basic Y ⟶ₚ Basic Z ⟶ₚ Basic (Y.sum Z))
  tens :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n)
      (m : Type) [DecidableEq m] [Fintype m] (Z : MumfordTate.Sys K m),
      Basic Y ⟶ₚ Basic Z ⟶ₚ Basic (Y.tens Z))
  reindex :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n)
      (m : Type) [DecidableEq m] [Fintype m] (e : n ≃ m),
      Basic Y ⟶ₚ StaticHigh m ⟶ₚ Static e ⟶ₚ Basic (Y.reindex e))
  twist :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n) (a : ℤ),
      Basic Y ⟶ₚ Static a ⟶ₚ Basic (Y.tateTwist (MumfordTate.tateSys.base bot_le) a))
  base :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (L : IntermediateField ℚ ℂ) [NumberField L] (h : K ≤ L)
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n),
      Basic Y ⟶ₚ Get L ⟶ₚ Basic (Y.base h))
  expr :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : MumfordTate.Sys K n) (e : Groups.TensorExpr),
      Basic Y ⟶ₚ Static e ⟶ₚ Basic (Y.eval e))
  unit :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K], Get K ⟶ₚ Basic (Groups.RSys.unit K _))
  input (F : Format) :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (θ : ℂ) (_ : External.primitive K θ) (p : F.Input K),
      Get θ ⟶ₚ p.token θ ⟶ₚ (Static p.rank ∧ₚ Basic p.sys))

attribute [pt_rule] PTCore.eval PTCore.tate PTCore.trivial PTCore.dual
  PTCore.sum PTCore.tens PTCore.reindex PTCore.twist PTCore.base PTCore.expr PTCore.unit

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
