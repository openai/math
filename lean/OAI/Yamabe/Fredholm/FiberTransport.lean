module
public import OAI.Yamabe.Fredholm.SignIsomorphism
public import OAI.Yamabe.Fredholm.PathLifting
public import Mathlib.Analysis.Convex.Segment

namespace OAI

/-!
# Transport between fibers of a sign local system

Totalized; has the expected properties for continuous paths in the good locus.
-/

noncomputable section

@[expose] public section

namespace Yamabe.Fredholm
open unitInterval

/-- Straight interpolation. -/
def segmentAt {B : Type*} [AddCommGroup B] [Module ℝ B] (x y : B) (t : I) :=
  (1 - (t : ℝ)) • x + (t : ℝ) • y

@[simp] theorem mixI_zero {B : Type*} [AddCommGroup B] [Module ℝ B] (x y : B) : segmentAt x y 0 = x := by
  simp [segmentAt]

@[simp] theorem mixI_one {B : Type*} [AddCommGroup B] [Module ℝ B] (x y : B) : segmentAt x y 1 = y := by
  simp [segmentAt]

namespace SignBundle

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] [∀ b, Torsor ℤˣ (P b)]
    (D : SignBundle P)

/-- Sign transport along a continuous good path between any two times. -/
@[irreducible]
def transportBetween (f : I → B) (a b : I) : P (f a) →ₛ P (f b) :=
  let s := Classical.epsilon fun s => D.ContinuousSection f s
  SignEquiv.pair (s a) (s b)

/-- Sign transport along a continuous good path between its endpoints. -/
def pathTransport (f : I → B) : P (f 0) →ₛ P (f 1) :=
  D.transportBetween f 0 1

end SignBundle

/-- Cast along equality of base points. -/
def signCast {B : Type*} (P : B → Type*) [∀ b, Torsor ℤˣ (P b)] {x y : B} (h : x = y) :
    P x →ₛ P y :=
  h ▸ SignEquiv.refl (P x)

@[simp] theorem signCast_refl {B : Type*} (P : B → Type*) [∀ b, Torsor ℤˣ (P b)] (x : B) :
    signCast P (Eq.refl x) = SignEquiv.refl _ := rfl

namespace SignBundle

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] [∀ b, Torsor ℤˣ (P b)]
    (D : SignBundle P)

/-- Transport along a line segment. -/
def segmentTransport [AddCommGroup B] [Module ℝ B] (x y : B) : P x →ₛ P y :=
  (signCast P (mixI_zero x y).symm).trans <|
    (D.pathTransport (segmentAt x y)).trans (signCast P (mixI_one x y))

end SignBundle
end Yamabe.Fredholm

end

end

end OAI
