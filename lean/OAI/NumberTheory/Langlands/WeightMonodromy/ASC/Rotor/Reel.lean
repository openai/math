module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Blows
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Fork
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Rotor certificate, emitter orientation

Like `OK`, without the need for all the primal geometry. We need only
slots on individual plates and their winding prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open scoped Ac

/-- Slots on a plate. -/
structure Bay (R : Arith) (G : Type) where
  tape : R.Bundle
  slot (g : G) (age : ℝ) : tape.Cut

variable {R : Arith} {G : Type}

/-- Agreement via a common over-bundle (to be reversed to `SameAt`). -/
def Canopy (v : Place R) (X Y : R.Bundle) (e : IsoA X.gen Y.gen) : Prop :=
  ∃ (S : R.Bundle) (f : Mor X.obj S.obj) (g : Mor Y.obj S.obj),
    (X.map S f).IsIso ∧ (Y.map S g).IsIso ∧
    e.hom ≫ₐ Y.map S g = X.map S f ∧
    (∀ a b, ((v.reduce a b).map f).IsIso) ∧ (∀ a b, ((v.reduce a b).map g).IsIso)

variable [Ambient R]

/-- Wound cut. -/
def Bay.coil (V : Bay R G) (X : R.Bundle) (D : G → ℝ → X.Cut) (d : ℝ → ℝ) :
    (V.tape.tensor X).Cut :=
  ⨆ g, ⨆ t, (Sb.pair _ _).rect (V.slot g (d t)) (D g t)

/-- Its price. -/
def Bay.price (V : Bay R G) (X : R.Bundle) (D : G → ℝ → X.Cut) (d : ℝ → ℝ) : EReal :=
  -(V.tape.tensor X).d (V.coil X D d)

/-- Tape slots for all plates. -/
abbrev Reel (R : Arith) (G : Type) := Plate → Bay R G

variable {S : Static}

/-- Price for marker winding. -/
def Reel.rate (V : Reel R G) {A : Alphabet} (X : R.Bundle) (φ : S.Cut A → X.Cut) :
    Rate S G A :=
  fun b D => (V b).price X (fun g t => φ ((D g).ge t))

variable {I : Type}

/-- Rotor certificate. `away` lists the places where the twist should do
nothing. -/
structure Runs (V : Reel R G) (away : Set (Place R))
    (M : Mount S R) (P : Palette S G I)
    (t : Fork M.r P.toStock) (C B τ : ℝ) : Prop where
  neutral : t.hot.bundle.Neutral
  same (v) (hv : v ∈ away) :
    Canopy v (M.r.tile P.Hot) t.hot.bundle (.refl _)
  keep (s : ℝ) : t.core.Clear (M.trait (P.k'.ge s))
  cold (s : ℝ) : t.core.Clear (M.trait (P.cold.ge s))
  latch : t.double.Fits t.double (M.r.iso P.latch).bdlGen
  blows : Blows P (V.rate t.core M.trait) (V.rate t.full M.trait) C B τ

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
