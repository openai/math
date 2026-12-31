module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Matinee: concrete screens and specialization

API. In arithmetic with passive register bundles (primal arithmetic,
but emitter statics), generic cuts of any bundle tensored with the
registers, and all cuts on any specialization window. Use normalized
screens. This allows building more screens (such as lens screens)
via visor restriction, without further register calculations.

For windows we use the raw rank corresponding to **degree** (i.e.,
includes the place weight factor). At retained primes the weight
will be one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open OrderDual

namespace ArithmeticIntersections.Regs

open GaloisReciprocity

variable {R : Arith} (r : Regs finiteKit.groupoid R)
variable (X : R.Bundle) (v : R.Place) (a b : ℝ)

def winSpect : TensorPP ((v.redPP a b).pull (tLeft X.inB)).toRawPP :=
  (v.redTensor a b).spectate X.inB

/-- Weave on windows (in primal order, like `weave`). -/
def weaveWin {A B : Alphabet} (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    Sb (v.reduce a b (X.tensor (r.tile A)).obj) →
    Sb (v.reduce a b (X.tensor (r.tile B)).obj) :=
  (winSpect X v a b).port (f.bind r.bus)

end ArithmeticIntersections.Regs

namespace GaloisReciprocity

open ArithmeticIntersections

variable {R : Arith} {S : Static} (M : MountOp S R) (X : R.Bundle)

namespace MountOp

/-- Generic scene. -/
structure Lobby where
  gen : Screen S
  raw {A : Alphabet} : gen.Cut A ≃o (X.tensor (M.r.tile A)).Cutᵒᵈ
  rank_gen : gen.rank = 1 ↔ 0 < X.rank
  rk_raw {A} (x : gen.Cut A) : rk (raw x) = X.rank * rk x
  raw_push {A B} (f : Port A B) (x : gen.Cut A) :
    raw (gen.push f x) = toDual (M.r.weave X f (raw x).ofDual)
  raw_st {A} (x : S.Cut A) :
    raw (gen.st x) = toDual ((tLeft X.gen).sub (M.trait x))

/-- Generic and window scenes on one bundle. -/
structure Matinee {v : R.Place} (s : Arith.Specialization v) (a b : ℝ)
    extends M.Lobby X where
  win : Screen S
  winRaw {A : Alphabet} :
    win.Cut A ≃o (Sb (v.reduce a b (X.tensor (M.r.tile A)).obj))ᵒᵈ
  rank_win : win.rank = 1 ↔ a < b ∧ 0 < X.rank
  rk_winRaw {A} (x : win.Cut A) :
    rk (winRaw x) = (Arith.width a b * X.rank * v.weight) * rk x
  winRaw_push {A B} (f : Port A B) (x : win.Cut A) :
    winRaw (win.push f x) = toDual (M.r.weaveWin X v a b f (winRaw x).ofDual)
  beam : Beam gen win
  winRaw_beam {A} (x : gen.Cut A) :
    winRaw (beam.cut x) =
      toDual (s.sp a b (X.tensor (M.r.tile A)) (raw x).ofDual)

end MountOp

open Arith

class MatineeAPI : Prop where
  lobby {R : Arith} [Ambient R] [Full R] [Trimmed R] {S : Static}
      {M : MountOp S R} (hM : M.Valid) (X) :
    Nonempty (M.Lobby X)
  matinee {R : Arith} [Ambient R] [Full R] [Trimmed R] {S : Static}
      {M : MountOp S R} (hM : M.Valid) (X) {v : R.Place}
      {s : Specialization v} (hs : s.Good) (a b) :
    Nonempty (M.Matinee X s a b)

end GaloisReciprocity
end OAI.NumberTheory.Langlands
