module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys

/-!
# External format of geometric expressions

Same constructors, semantics and Valid as in `GeoSpec`,
using numbered index sets and the eager Cells format.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups

/-- Basis index set. -/
structure Idx extends FI where
  label : Label α

instance : CoeSort Idx Type where coe i := i.α

abbrev Idx.of {α : Type} [DecidableEq α] [Fintype α] (label : Label α) : Idx := { α, label }
abbrev Idx.std (n : ℕ) : Idx := .of (.fin n)
abbrev Idx.unit : Idx := .of .unit
abbrev Idx.sum (i j : Idx) : Idx := .of (i.label.sum j.label)
abbrev Idx.prod (i j : Idx) : Idx := .of (i.label.prod j.label)

inductive Expr (K : IntermediateField ℚ ℂ) : Idx → Type 1 where
  | rat {i : Idx} (A : Object ℚ) (r : A.Frames i) : Expr K i
  | cell {i : Idx} (A : Object K) (r : A.Frames i) : Expr K i
  | tate : Expr K .unit
  | unit : Expr K .unit
  | sum {i j} (e : Expr K i) (f : Expr K j) : Expr K (i.sum j)
  | tens {i j} (e : Expr K i) (f : Expr K j) : Expr K (i.prod j)
  | dual {i} (e : Expr K i) : Expr K i
  | sub {i j : Idx} (e : Expr K i) (b : Matrix i j ℚ) : Expr K j
  | quot {i j : Idx} (e : Expr K i) (b : Matrix j i ℚ) : Expr K j

namespace Expr

variable {K : IntermediateField ℚ ℂ} (pp : Deep.PP) {i j : Idx}

def tag : ∀ {i}, Expr K i → ℕ
  | _, .rat .. => 0
  | _, .cell .. => 1
  | _, .tate => 2
  | _, .unit => 3
  | _, .sum .. => 4
  | _, .tens .. => 5
  | _, .dual .. => 6
  | _, .sub .. => 7
  | _, .quot .. => 8

/-- At each node dimension and constructor tag, then payload. -/
def input {i} (e : Expr K i) : Format :=
  .nat i.label.n ∧ₙ .nat e.tag ∧ₙ
    match i, e with
    | i, .rat A r => .object .rat A ∧ₙ .bases .rat A.label i.label r
    | i, .cell A r => .object .coeff A ∧ₙ .bases .coeff A.label i.label r
    | _, .tate => .nat 0
    | _, .unit => .nat 0
    | _, .sum f g => input f ∧ₙ input g
    | _, .tens f g => input f ∧ₙ input g
    | _, .dual f => input f
    | j, @Expr.sub _ i _ f b => input f ∧ₙ .matrix i.label j.label .rat b
    | j, @Expr.quot _ i _ f b => input f ∧ₙ .matrix j.label i.label .rat b

section

variable (X : Sys K i) (Y : Sys K j) (b : Matrix j i ℚ)

def Mono : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Injective (b.map (algebraMap ℚ ℂ)).mulVec

def Epi : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Surjective (b.map (algebraMap ℚ ℂ)).mulVec

def dRMat : Format :=
  provide fun d : Matrix j i K =>
    require (d.map (algebraMap K ℂ) = X.dR Y (b.map (algebraMap ℚ ℂ)))
      (.matrix j.label i.label .coeff d)

end

/-- Possible evaluation of expression (free choices of de Rham bases
at subquotient steps). -/
def Fits : ∀ {i}, Expr K i → Sys K i → Prop
  | _, .rat _ r, X => X = r.sys pp K
  | _, .cell _ r, X => X = r.sys pp K
  | _, .tate, X => X = tateSys.base bot_le
  | _, .unit, X => X = RSys.unit _ _
  | _, .sum e f, X => ∃ Y Z, Fits e Y ∧ Fits f Z ∧ X = Y.sum Z
  | _, .tens e f, X => ∃ Y Z, Fits e Y ∧ Fits f Z ∧ X = Y.tens Z
  | _, .dual e, X => ∃ Y, Fits e Y ∧ X = Y.dual
  | _, .sub e b, X => ∃ Y, Fits e Y ∧ Mono X Y b
  | _, .quot e b, X => ∃ Y, Fits e Y ∧ Epi Y X b

def Valid (e : Expr K i) : Prop := ∃ X, e.Fits pp X

/-- At each subquotient step give de Rham matrix. -/
def frames : ∀ {i}, Expr K i → Sys K i → Format
  | _, .rat _ r, X => require (X = r.sys pp K) (.nat 0)
  | _, .cell _ r, X => require (X = r.sys pp K) (.nat 0)
  | _, .tate, X => require (X = tateSys.base bot_le) (.nat 0)
  | _, .unit, X => require (X = RSys.unit _ _) (.nat 0)
  | _, .sum e f, X =>
    provide fun Y => provide fun Z =>
      require (e.Fits pp Y ∧ f.Fits pp Z ∧ X = Y.sum Z) (frames e Y ∧ₙ frames f Z)
  | _, .tens e f, X =>
    provide fun Y => provide fun Z =>
      require (e.Fits pp Y ∧ f.Fits pp Z ∧ X = Y.tens Z) (frames e Y ∧ₙ frames f Z)
  | _, .dual e, X =>
    provide fun Y => require (e.Fits pp Y ∧ X = Y.dual) (frames e Y)
  | _, .sub e b, X =>
    provide fun Y => require (e.Fits pp Y ∧ Mono X Y b) (frames e Y ∧ₙ dRMat X Y b)
  | _, .quot e b, X =>
    provide fun Y => require (e.Fits pp Y ∧ Epi Y X b) (frames e Y ∧ₙ dRMat Y X b)

end Expr

/-- Overall input (number field and expression). -/
structure Problem where
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  i : Idx
  expr : Expr K i

attribute [instance] Problem.nf

def Problem.input (x : Problem) : Format := .field x.K ∧ₙ x.expr.input

end OAI.NumberTheory.Transcendence.Effective.Codec
