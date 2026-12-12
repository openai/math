module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.RationalModel
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Reduction
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeGauge
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Internal geometric stages towards PT reduction

* GenericSources: weight/source reduction at a single generic point,
  à la MumfordTate.Realization.WeightReduction.
* ReductionTables: after shrinking to a suitable model of the function
  field, obtain all output data for PTReduce, by fixed tables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry Groups MumfordTate Matrix

variable {A : Type} [CommRing A]
variable {k : Type} [Field k] {s : k →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]

structure SmoothProjCell (X : Cell (SchFT A)) : Prop where
  smooth (j : X.ι) : Smooth (X.X j).π
  projective (j : X.ι) : IsProjective (X.X j).π

def TwistedSource (Y : GSys s n) (X : Cell (SchFT k)) (i a : ℤ) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (b : X.BBasis s i m),
    Y.Subquotient ((X.gsys s i b).tateTwist (GSys.tate s) a)

def EmbedsTwisted (Y : GSys s n) (X : Cell (SchFT k)) (i a : ℤ) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (b : X.BBasis s i m)
    (f : Matrix m n ℂ),
    Y.IsHom ((X.gsys s i b).tateTwist (GSys.tate s) a) f ∧ Function.Injective f.mulVec

structure HasSources (Y : GSys s n) : Prop where
  top : ∃ (U : SchFT k) (d : ℕ) (a : ℤ), Smooth U.π ∧ IsAffine U.X ∧
    (∀ x, U.π.rdim x = d) ∧ 0 ≤ a ∧ TwistedSource Y (Cell.single U) d a
  proper : ∃ (X : Cell (SchFT k)) (i a : ℤ), SmoothProjCell X ∧ 0 ≤ a ∧ TwistedSource Y X i a
  weights : Y.GoodWeights (hodgeGauge s)
  pure (w : ℤ) (h : Y.PureWeight (hodgeGauge s) w) :
    ∃ (U : SchFT k) (d : ℕ) (i a : ℤ), Smooth U.π ∧ IsProjective U.π ∧
      (∀ x, U.π.rdim x = d) ∧ 0 ≤ a ∧ i - 2*a = w ∧ EmbedsTwisted Y (Cell.single U) i a

class GenericSources : Prop where
  has {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
    {n : Type} [DecidableEq n] [Fintype n]
    (Y : GSys s n) : IsNori s Y → HasSources Y
  cut {k : Type} [Field k] [CharZero k] (s : k →+* ℂ)
    {X : Cell (SchFT k)} (h : SmoothProjCell X)
    (i d w a : ℤ) (e : w + 1 = i - d - 2*a)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (b : X.BBasis s i n) (u : (X.through d).high.BBasis s i m) :
    LinearMap.range (Cell.pullMat s (X.through d).proj u b).mulVecLin =
      ((X.gsys s i b).tateTwist (GSys.tate s) a).W (hodgeGauge s) w

/-! ## Tables -/

variable {K : IntermediateField ℚ ℂ}
variable {m : Type} [DecidableEq m] [Fintype m]

/-- Coefficients for Betti and de Rham matrices in a span
`Y ← Z → X` over the given parameter space.
n, m: coordinate types for Y resp. X. -/
structure LinkTable (A : Type) [CommRing A] (n m : Type) where
  d : ℕ
  b : (Sp A).pt ℂ → Matrix n (Fin d) ℂ × Matrix m (Fin d) ℂ
  step : Tame.Step b
  leftD : Matrix n (Fin d) A
  rightD : Matrix m (Fin d) A

def LinkTable.Reads {Y : Sys K n} {X : Sys K m} (c : LinkTable A n m) (t : A →+* K)
    (L : SourceLink Y X c.d) : Prop :=
  (L.left,L.right) = c.b (complexPoint t) ∧
  L.leftD = c.leftD.map ((algebraMap K ℂ).comp t) ∧
  L.rightD = c.rightD.map ((algebraMap K ℂ).comp t)

/-- Tables giving all flags. -/
structure FlagTable (A : Type) [CommRing A] (n : Type) where
  bound : ℕ
  b : (Sp A).pt ℂ → ℤ → Submodule ℂ (n → ℂ)
  step : Tame.Step b
  weight : ℤ → Matrix n n A
  hodge : ℤ → Matrix n n A

def colsAt {A : Type} [CommRing A] {n m : Type} [Fintype m]
    (C : Matrix n m A) (u : A →+* ℂ) : Submodule ℂ (n → ℂ) :=
  LinearMap.range (C.map u).mulVecLin

structure FlagTable.Reads (c : FlagTable A n) (Y : Sys K n) (t : A →+* K) : Prop where
  bounds : FlagBounds Y c.bound
  betti : Y.W RI.hod = c.b (complexPoint t)
  weight (w : ℤ) : Y.dRSub (Y.W RI.hod w) =
    colsAt (c.weight w) ((algebraMap K ℂ).comp t)
  hodge (p : ℤ) : Y.FdR RI.hod p =
    colsAt (c.hodge p) ((algebraMap K ℂ).comp t)

variable [CharZero k] {M : ModelQ k}

structure TableReduction (T : Template M n) : Prop where
  flags : ∃ (N : ModelQ k) (e : M ≤ N) (c : FlagTable N n),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
      c.Reads (T.eval (t.comp (ModelQ.into e))) t
  top : ∃ (S : TopSource) (N : ModelQ k) (e : M ≤ N)
      (u : S.B →+* N) (c : LinkTable N n (Fin S.m)),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
      ∃ L : SourceLink (T.eval (t.comp (ModelQ.into e))) (S.eval (t.comp u)) c.d,
        L.Presents ∧ c.Reads t L
  proper : ∃ (S : ProperSource) (N : ModelQ k) (e : M ≤ N)
      (u : S.B →+* N) (c : LinkTable N n (Fin S.m)),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
      ∃ L : SourceLink (T.eval (t.comp (ModelQ.into e))) (S.eval (t.comp u)) c.d,
        L.Presents ∧ c.Reads t L
  grZero : ∃ (S : GrZeroSource) (N : ModelQ k) (e : M ≤ N)
      (u : S.B →+* N) (c : LinkTable N n (Fin S.m)),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (t : N →+* K),
      ∃ L : SourceLink (T.eval (t.comp (ModelQ.into e))) (S.eval (t.comp u)) c.d,
        L.EmbedsGr 0 ∧ c.Reads t L

class ReductionTables : Prop where
  reduce {k : Type} [Field k] [CharZero k] (M : ModelQ k)
    {n : Type} [DecidableEq n] [Fintype n] (T : Template M n) :
    TableReduction T

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
