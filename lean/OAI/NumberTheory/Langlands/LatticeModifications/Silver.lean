module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Radial
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-! # Shutter reads for split-coefficient mosaic poses

For the main representation. Piecewise basis in split columns, over any
ring of simultaneous integral coefficients. Specializes in a donor scope
together with a map of the coefficient ring to the integral Witt vectors
of that scope.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]

namespace FieldSetup

structure Silver (S : FieldSetup F) (A : Type) [CommRing A] where
  Λ : Period S.Main
  lo : ℝ
  hi : ℝ
  basis : ℝ → S.Rows A × S.Rows A
  power : ℝ → S.Main → ℕ

namespace Silver

variable {S : FieldSetup F} {A : Type} [CommRing A] (b : S.Silver A)
  {p : Nat.Primes} (l : S.Scope p) (f : A →+* FrameC p)

def Step : Prop :=
  StepOn b.basis (Set.Ioc b.lo b.hi) ∧ StepOn b.power (Set.Ioc b.lo b.hi)

def frame (u : ℝ) : Fr p S.Main :=
  if u ∈ Set.Ioc b.lo b.hi then
    l.Bf⁻¹ * GeneralLinearGroup.map f (S.splitW (b.basis u)) *
      gdiag (fun i => (Coil.beta p).z ^ b.power u i)
  else 1

def traj : Traj p S.Main where
  Λ := b.Λ
  M u :=
    let k := after p b.lo u
    Coil.twist p k (b.frame l f (u + k * Digit.logP p))

structure Reads (x : Traj p S.Main) : Prop where
  span : b.hi ≤ b.lo + Digit.logP p
  integral : Period.lat (b.Λ.fin p) = Period.lat 1
  full : (b.traj l f).Fully x 1

end Silver
end FieldSetup

class HaveSilver : Prop where
  readings {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {A : Type} [CommRing A]
    {a : S.QuakeShape} {s : Bool} (m : Mosaic (a.arr s).word)
    (x : MGL S.n (Adele F)) (v : m.Levels) (δ : m.Bases A)
    (t : S.clock.Color) (w : S.clock.Variant) (j : ℝ) :
    ∃ b : S.Silver A, b.Step ∧
      ∀ (p : Nat.Primes) (l : S.Scope p) (f : A →+* AinfC p) (y : (a.star l).Site s),
        primePart p x = 1 →
        S.clock.Strict (a.order s) t →
        (∀ i, t i ∈ Set.Icc shutter (shutter + Digit.logP p)) →
        y.label = toAuto x →
        y.string.lat = (a.mint s l m v (m.sendBases f δ)).lat →
        b.Reads l ((algebraMap _ _).comp f) (y.path (S.dial t w) none j)

end OAI.NumberTheory.Langlands.LatticeModifications
