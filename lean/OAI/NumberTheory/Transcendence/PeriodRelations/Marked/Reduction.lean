module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Algorithms
public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Representation

/-!
# PT geometry reduction APIs

Assembly nodes:

* `PTFlags`: Static Betti weight filtration and bounds, View filtrations.
* `PTReduce`: Reduce to
  - top cohomology of a smooth affine,
  - a cell of smooth projectives,
  - (for weight-zero graded) a single smooth projective.

For the first two this is a subquotient presentation: the user input is
a subquotient of a twist of an alternative cohomology, with accompanying
matrices. For gr₀ it's an **embedding** of the graded. The alternative
family is itself static, consisting of smooth terms, and with de Rham
frames represented directly by relative de Rham classes.

No need to stratify according to motivic groups here. Instead the idea
is to spread subquotients by working at the level of Gauges (operations
on all cell cohomology over a field).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry Groups Matrix MumfordTate Polytime

variable {K : IntermediateField ℚ ℂ} {n m : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-! ## Filtrations -/

/-- Bounds on Hodge indices and filtrations in an archimedean realization. -/
structure FlagBounds (Y : Sys K n) (d : ℕ) : Prop where
  indices (i : ℤ × ℤ) : Y.hodgePiece RI.hod i ≠ ⊥ → |i.1| ≤ d ∧ |i.2| ≤ d
  W_bot {w : ℤ} (h : w < -(d : ℤ)) : Y.W RI.hod w = ⊥
  W_top {w : ℤ} (h : d ≤ w) : Y.W RI.hod w = ⊤
  F_bot {p : ℤ} (h : d < p) : Y.F RI.hod p = ⊥
  F_top {p : ℤ} (h : p ≤ -(d : ℤ)) : Y.F RI.hod p = ⊤

class PTFlags : Prop where
  bounds :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ SOMEP d, Ensure (FlagBounds Y d) (Static d))
  W :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ Static (Y.W RI.hod))
  W_view :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (Y.W RI.hod))
  WdR :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (fun w => Y.dRSub (Y.W RI.hod w)))
  FdR :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n] (Y : Sys K n),
      Basic Y ⟶ₚ ConstructibleMaps.View (Y.FdR RI.hod))

attribute [pt_rule] PTFlags.W PTFlags.W_view PTFlags.WdR PTFlags.FdR

/-! ## Output format for presentations -/

/-- Y ← Z → X, a span of systems. -/
structure SourceLink (Y : Sys K n) (X : Sys K m) (d : ℕ) where
  Z : Sys K (Fin d)
  left : Matrix n (Fin d) ℂ
  right : Matrix m (Fin d) ℂ
  hom_left : Z.IsHom Y left
  hom_right : Z.IsHom X right

namespace SourceLink

variable {Y : Sys K n} {X : Sys K m} {d : ℕ} (L : SourceLink Y X d)

abbrev leftD := L.Z.dR Y L.left
abbrev rightD := L.Z.dR X L.right

/-- Subquotient presentation of Y. -/
structure Presents : Prop where
  surj : Function.Surjective L.left.mulVec
  inj : Function.Injective L.right.mulVec

theorem Presents.subquotient (h : L.Presents) : Y.Subquotient X :=
  ⟨.of (Fin d), L.Z, L.right, L.left, L.hom_right, h.inj, L.hom_left, h.surj⟩

/-- Embedding of a weight graded into X. -/
structure EmbedsGr (w : ℤ) : Prop where
  inj : Function.Injective L.left.mulVec
  range : LinearMap.range L.left.mulVecLin = Y.W RI.hod w
  ker : LinearMap.ker L.right.mulVecLin = (Y.W RI.hod (w-1)).comap L.left.mulVecLin

def data [PRep n] [PRep m] :=
  Static L.left ∧ₚ Static L.right ∧ₚ Get L.left ∧ₚ Get L.right ∧ₚ Get L.leftD ∧ₚ Get L.rightD

end SourceLink

/-! ## Alternative families -/

variable {A : Type} [CommRing A]

/-- A frame represented directly by relative de Rham classes. -/
def DFrame.Direct {X : Cell (SchFT A)} {i : ℤ} (r : DFrame X i n) : Prop :=
  ∃ η : n → X.HN i,
    ∀ {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k}
      (x : Fiber X t) (j : n),
      r.d s x j = x.cell.fromN i (x.π.pullN i (η j))

abbrev Frame.Direct {X : Cell (SchFT A)} {i : ℤ} (r : Frame X i n) : Prop :=
  r.toDFrame.Direct

abbrev Frame.evalTwist {X : Cell (SchFT A)} {i : ℤ} (r : Frame X i n)
    (a : ℤ) (t : A →+* K) : Sys K n :=
  ((Template.cell r).eval t).tateTwist (tateSys.base bot_le) a

/-- Single smooth affine, top degree. -/
structure TopSource where
  B : BaseQ
  domain : IsDomain B
  X : SchFT B
  smooth : Smooth X.π
  affine : IsAffine X.X
  d : ℕ
  dim (x : X.X) : X.π.rdim x = d
  twist : ℤ
  nonneg : 0 ≤ twist
  m : ℕ
  frame : Frame (Cell.single X) d (Fin m)
  direct : frame.Direct

/-- Cell of smooth projectives. -/
structure ProperSource where
  B : BaseQ
  domain : IsDomain B
  X : Cell (SchFT B)
  smooth (j : X.ι) : Smooth (X.X j).π
  projective (j : X.ι) : IsProjective (X.X j).π
  i : ℤ
  twist : ℤ
  nonneg : 0 ≤ twist
  m : ℕ
  frame : Frame X i (Fin m)
  direct : frame.Direct

/-- Single smooth projective, twist giving weight zero. -/
structure GrZeroSource where
  B : BaseQ
  domain : IsDomain B
  X : SchFT B
  smooth : Smooth X.π
  projective : IsProjective X.π
  d : ℕ
  dim (x : X.X) : X.π.rdim x = d
  i : ℤ
  twist : ℤ
  nonneg : 0 ≤ twist
  weight : i = 2 * twist
  m : ℕ
  frame : Frame (Cell.single X) i (Fin m)
  direct : frame.Direct

abbrev TopSource.eval (S : TopSource) (t : S.B →+* K) : Sys K (Fin S.m) :=
  S.frame.evalTwist S.twist t

abbrev ProperSource.eval (S : ProperSource) (t : S.B →+* K) : Sys K (Fin S.m) :=
  S.frame.evalTwist S.twist t

abbrev GrZeroSource.eval (S : GrZeroSource) (t : S.B →+* K) : Sys K (Fin S.m) :=
  S.frame.evalTwist S.twist t

/-! ## Reduction algorithms

Each source S is supplied statically; once a PT algorithm has obtained
it, one can freeze it (`pt_freeze S => ...`) or call a continuation
uniform in S. The mediator width d is static too.
-/

class PTReduce : Prop where
  top :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
      SOMEP (S : TopSource) (t : S.B →+* K) (d : ℕ) (L : SourceLink Y (S.eval t) d),
        Ensure L.Presents (StaticHigh S ∧ₚ Dot t ∧ₚ Static d ∧ₚ L.data))
  proper :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
      SOMEP (S : ProperSource) (t : S.B →+* K) (d : ℕ) (L : SourceLink Y (S.eval t) d),
        Ensure L.Presents (StaticHigh S ∧ₚ Dot t ∧ₚ Static d ∧ₚ L.data))
  grZero :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ
      SOMEP (S : GrZeroSource) (t : S.B →+* K) (d : ℕ) (L : SourceLink Y (S.eval t) d),
        Ensure (L.EmbedsGr 0) (StaticHigh S ∧ₚ Dot t ∧ₚ Static d ∧ₚ L.data))

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
