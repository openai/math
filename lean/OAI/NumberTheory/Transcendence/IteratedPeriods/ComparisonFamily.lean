module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.Analysis.MatrixConnection
public import OAI.Analysis.Nash.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs

/-!
# Families of marked comparison systems

A family gives a comparison matrix from Betti to de Rham coordinates and
a Deligne torus action on the Betti coordinates. Analyticity, rationality,
and the tensor description of the fiber group are properties of the
specified comparison domain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups

variable {X Y : Type}

/-- A comparison matrix and a family of operators on a specified domain.
Values outside `U` are not intended to matter. -/
@[ext]
structure ComparisonFamily (U : Set X) (n : Type) [DecidableEq n] [Fintype n] where
  comparison : X → GL n ℂ
  hodgeAction : X → HT → GL n ℂ

namespace ComparisonFamily

variable {U : Set X} {V : Set Y}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (P : ComparisonFamily U n) (Q : ComparisonFamily U m)

/-- The system at a point, with coefficient field ℂ (so the period-matrix slot
is passive: the system group is computed from `hodgeAction` only). -/
@[simps]
def fiber (x : X) : RSys ⊤ HT n where
  P := P.comparison x
  T := P.hodgeAction x

/-- Putative Mumford–Tate group of the fiber at `x`. -/
abbrev group (x : X) : Subgroup (GL n ℂ) :=
  (P.fiber x).group

/-- Pullback. We infer the target domain; that it's mapped into the original domain
will be an assumption as needed. -/
@[simps]
def pullback (f : Y → X) : ComparisonFamily V n where
  comparison y := P.comparison (f y)
  hodgeAction y := P.hodgeAction (f y)

variable (U) in
/-- Constant unit on `U`. -/
@[simps]
def unit : ComparisonFamily U Unit where
  comparison _ := 1
  hodgeAction _ _ := 1

@[simps]
def directSum : ComparisonFamily U (n ⊕ m) where
  comparison x := glSum (P.comparison x, Q.comparison x)
  hodgeAction x t := glSum (P.hodgeAction x t, Q.hodgeAction x t)

@[simps]
def tensor : ComparisonFamily U (n × m) where
  comparison x := glTens (P.comparison x, Q.comparison x)
  hodgeAction x t := glTens (P.hodgeAction x t, Q.hodgeAction x t)

@[simps]
def dual : ComparisonFamily U n where
  comparison x := glDual (P.comparison x)
  hodgeAction x t := glDual (P.hodgeAction x t)

@[simps]
def eval (e : TensorExpr) : ComparisonFamily U (e.idx n) where
  comparison x := e.eval (P.comparison x)
  hodgeAction x t := e.eval (P.hodgeAction x t)

lemma eval_x : P.eval .x = P := rfl

lemma eval_one : P.eval .one = unit U := rfl

lemma eval_plus (e f : TensorExpr) :
    P.eval (e.plus f) = (P.eval e).directSum (P.eval f) := rfl

lemma eval_tens (e f : TensorExpr) :
    P.eval (e.tens f) = (P.eval e).tensor (P.eval f) := rfl

lemma eval_dual (e : TensorExpr) : P.eval e.dual = (P.eval e).dual := rfl

lemma fiber_pullback (f : Y → X) (y : Y) :
    (P.pullback (V := V) f).fiber y = P.fiber (f y) := rfl

lemma fiber_unit (x : X) :
    (unit U).fiber x = RSys.unit ⊤ HT := rfl

lemma fiber_directSum (x : X) :
    (P.directSum Q).fiber x = (P.fiber x).sum (Q.fiber x) := rfl

lemma fiber_tensor (x : X) :
    (P.tensor Q).fiber x = (P.fiber x).tens (Q.fiber x) := rfl

lemma fiber_dual (x : X) : P.dual.fiber x = (P.fiber x).dual := rfl

lemma fiber_eval (e : TensorExpr) (x : X) :
    (P.eval e).fiber x = (P.fiber x).eval e := rfl

end ComparisonFamily

open Filter Matrix OAI.Analysis.Nash OAI.Analysis.MatrixConnection
open scoped Topology Matrix.Norms.Elementwise

namespace ComparisonFamily

variable {X ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n]

/-- Comparison as matrix. -/
def comparisonMatrix {U : Set X} (P : ComparisonFamily U n) (x : X) : Matrix n n ℂ := (P.comparison x).val

/-- Fiberwise and local analytic/Nash conditions. -/
structure IsAnalytic {U : Set (ι → ℂ)} (P : ComparisonFamily U n) : Prop where
  isOpen : IsOpen U
  isMHS {x : ι → ℂ} (hx : x ∈ U) : (P.fiber x).IsMHS id
  loc_W {x : ι → ℂ} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, (P.fiber y).W id = (P.fiber x).W id
  continuous {x : ι → ℂ} (hx : x ∈ U) (t) : ContinuousAt (fun y => P.hodgeAction y t) x
  analytic {x : ι → ℂ} (hx : x ∈ U) : AnalyticAt ℂ P.comparisonMatrix x
  conn {x : ι → ℂ} (hx : x ∈ U) [DecidableEq ι] (i : ι) :
    NashAt x (fun y => connection P.comparisonMatrix y (Pi.single i 1))
  filt {x : ι → ℂ} (hx : x ∈ U) (p : ℤ) :
    ∃ A : (ι → ℂ) → Matrix n n ℂ, NashAt x A ∧
      ∀ᶠ y in 𝓝 x, MumfordTate.Spec.Projects (A y) ((P.fiber y).FdR id p)

/-- In these markings the weights are realized by the given coordinate weights. -/
def HasCoordinateWeights {U : Set X} (P : ComparisonFamily U n) (wt : n → ℤ) : Prop :=
  ∀ x ∈ U, ∀ k v, v ∈ (P.fiber x).W id k ↔ ∀ i, k < wt i → v i = 0

open Groups

/-- One tensor vector cutting out this group; the invariant persists and
its comparison is Nash. -/
def HasDefiningTensor {U : Set (ι → ℂ)} (P : ComparisonFamily U n) (x : ι → ℂ) : Prop :=
  ∃ (e : TensorExpr) (v : e.idx n → ℂ), IsRationalPoint ℚ v ∧
    (∀ g, g ∈ P.group x ↔ (e.eval g).val *ᵥ v = v) ∧
    (∀ᶠ y in 𝓝 x, ∀ g ∈ P.group y, (e.eval g).val *ᵥ v = v) ∧
    NashAt x (fun y => ((P.eval e).comparison y).val *ᵥ v)

end ComparisonFamily

open Groups

/-- Weights on coordinates of a tensor expression. -/
def tensorWeights {n : Type} [DecidableEq n] [Fintype n] (e : TensorExpr) (wt : n → ℤ) :
    e.idx n → ℤ :=
  TensorExpr.rec (motive := fun f => f.idx n → ℤ)
    wt (fun _ => 0)
    (fun _ _ p q => Sum.elim p q)
    (fun _ _ p q i => p i.1 + q i.2)
    (fun _ p i => -p i) e

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Subgroup defined by a rational tensor vector. -/
def HasTensorStabilizer (e : TensorExpr) (G : Subgroup (GL n ℂ)) : Prop :=
  ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v = v

/-- Effective Hodge degrees, with upper bound. -/
def HasHodgeBounds (X : RSys ⊤ HT n) (N : ℤ) : Prop :=
  X.F id 0 = ⊤ ∧ X.F id N = ⊥

/-- Uniform tensor recipe cutting out the group generated jointly. -/
def HasUniformDefiningTensors : Prop :=
  ∀ (n : Type) [DecidableEq n] [Fintype n] (N : ℤ),
    ∃ e, ∀ (ι : Type) (X : ι → RSys ⊤ HT n), (∀ i, (X i).IsMHS id) →
      (∀ i, HasHodgeBounds (X i) N) → (∀ i j, (X i).W id = (X j).W id) →
      HasTensorStabilizer e (zSubgroupClosureOver ℚ {g : GL n ℂ | ∃ i, g ∈ (X i).group})

namespace ComparisonFamily

attribute [local instance 100] LieRing.ofAssociativeRing

open Groups OAI.Analysis.MatrixConnection

variable {ι n : Type} [DecidableEq n] [Fintype n]
variable {U : Set (ι → ℂ)} (P : ComparisonFamily U n)

/-- The family result at one point. -/
structure FullDiscrepancyAt [Fintype ι] (x : ι → ℂ) : Prop where
  cut : P.HasDefiningTensor x
  range_eq_lieOf : (discrepancy x P.comparisonMatrix).range = (lieOf (P.group x)).toSubmodule

/-- Add dummy coordinates on the right. -/
def extendParameters (κ : Type) :
    ComparisonFamily ((fun y : ι ⊕ κ → ℂ => y ∘ Sum.inl) ⁻¹' U) n :=
  P.pullback (fun y => y ∘ Sum.inl)

end ComparisonFamily

end OAI.NumberTheory.Transcendence.IteratedPeriods
