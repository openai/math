module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Compare
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic

/-!
# Inner and outer boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev Z (N J : ℕ) := Fin J → ZMod N

/-- Allowed error for a channel comparison. -/
def err (L : ℝ) : ℝ := (Real.exp L ^ 10)⁻¹

/-- Orthogonal transformation. -/
def Orthogonal {r : ℕ} (U : Vec r → Vec r) : Prop :=
  ∀ x y, U x ⬝ᵥ U y = x ⬝ᵥ y

/-- Data for discretizing the y-vector, shifting and rotating. -/
structure YKit (r : ℕ) where
  Box : Type
  [box_finite : Fintype Box]
  [box_nonempty : Nonempty Box]
  offset : Box → Vec r
  Noise : Type
  [noise_finite : Fintype Noise]
  [noise_nonempty : Nonempty Noise]
  jitter : Noise → Fin r → ℤ
  rot {n : ℕ} : (Vec r → Vec r) → Equiv.Perm (Box × Z n r)
  coarse {n : ℕ} : (Box × Z n r) → Box × Z n r

attribute [instance] YKit.box_finite YKit.box_nonempty YKit.noise_finite YKit.noise_nonempty

namespace YKit

variable {r : ℕ} (K : YKit r)

/-- Outer box and inner mesh. -/
abbrev Y (n : ℕ) := K.Box × Z n r

variable {n : ℕ}

/-- Grid location. -/
def point (y : K.Y n) (i : Fin r) : ℝ :=
  K.offset y.1 i + (y.2 i).val / (n : ℝ)

/-- Translation within box. -/
def shift (u : Z n r) (y : K.Y n) : K.Y n :=
  (y.1, y.2 + u)

/-- Noisy reading. -/
def read (y : K.Y n) (t : K.Noise) : K.Y n :=
  K.shift (fun i => K.jitter t i) y

/-- Mesh properties for one resolution. -/
structure Fine (L : ℝ) (n : ℕ) : Prop where
  bound (y : K.Y n) (i) :
    |K.point y i| ≤ Real.exp L ^ 100
  read_injective (y : K.Y n) :
    Function.Injective (K.read y)
  coarse_read :
    Usual (err L) (fun z : K.Y n × K.Noise => K.coarse (K.read z.1 z.2) = K.coarse z.1)
  coarse_box (y : K.Y n) :
    (K.coarse y).1 = y.1
  coarse_point (y : K.Y n) (i) :
    n * |K.point (K.coarse y) i - K.point y i| ≤ Real.exp L ^ 70
  rot_ok {U} (hu : Orthogonal U) :
    Usual (err L) (fun y : K.Y n =>
      ∀ i, n * |K.point (K.rot U y) i - U (K.point y) i| ≤ Real.exp L)
  shift_ok (u : Fin r → ℤ) (hu : ∀ i, |(u i : ℝ)| ≤ n / Real.exp L ^ 15) :
    Usual (err L) (fun y : K.Y n =>
      ∀ i, K.point (K.shift (fun j => u j) y) i = K.point y i + u i / (n : ℝ))

/-- Mesh properties. -/
structure Good (L : ℝ) : Prop where
  card_box : (Nat.card K.Box : ℝ) ≤ (Real.exp L ^ 100) ^ r
  card_noise : (Nat.card K.Noise : ℝ) ≤ (Real.exp L ^ 51) ^ r
  offset (b : K.Box) (i) : |K.offset b i| ≤ Real.exp L ^ 100
  fine {n : ℕ} (hn : Real.exp L ^ 2000 ≤ (n : ℝ)) :
    K.Fine L n

end YKit
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
