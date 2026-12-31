module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMPoint

/-!
# Negative CM channels

This is the finite geometry interface for §73.4: the noise comparisons in
G2d and G2f, after simplifying to real translations/data. We use floor and
unsigned representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open scoped ComplexConjugate

/-- Splitting off a coarse bin in a Gaussian residue. -/
structure BinKit (N : ℕ) where
  Bin : Type
  [bin_finite : Fintype Bin]
  [bin_nonempty : Nonempty Bin]
  Rest : Type
  [rest_finite : Fintype Rest]
  [rest_nonempty : Nonempty Rest]
  split : Tint N ≃ Bin × Rest

attribute [instance] BinKit.bin_finite BinKit.bin_nonempty BinKit.rest_finite BinKit.rest_nonempty

namespace Neg

variable {r d N n J : ℕ}

/-- The v-operand masking values against w. -/
def mask (p : Packet N d) (w : W N d J) (v : Fin J → ℤ) : W N d J :=
  fun l j => w l j - (↑((p.β l)⁻¹) : Tint N) * v j

/-- Coarse reading. -/
def bin (B : BinKit N) (p : Packet N d) (w : W N d J) : Fin d → Fin J → B.Bin :=
  fun l j => (B.split (p.paint w l j)).1

/-- Lift with unsigned representatives. -/
def unsigned (z : Tint N) : ℂ := ⟨z.re.val, z.im.val⟩

variable (K : YKit r) (ω : Tone d r) (γ : Fin J → ℝ)

/-- Real shift for the shear. -/
def amount (p : Packet N d) (w : W N d J) : Vec r :=
  fun i => ∑ l, ∑ j,
    ((p.α l)⁻¹ * conj (ω l i) * γ j * unsigned (p.paint w l j)).re

/-- Shear, acting on y. -/
def shear (p : Packet N d) (w : W N d J) : K.Y n → K.Y n :=
  K.shift (fun i => -(⌊(n : ℝ) * amount ω γ p w i⌋ : ZMod n))

/-- Desired shift. -/
def literal (b : Vec r) (v : Fin J → ℤ) : K.Y n → K.Y n :=
  K.shift (fun i => -(⌊(n : ℝ) * (b i * ∑ j, γ j * v j)⌋ : ZMod n))

variable {ω γ}

/-- Comparison estimates. Applied with specified hypotheses; see
`OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMGeometry`. -/
structure Estimates (n : ℕ) (B : BinKit N) (L : ℝ) (ω : Tone d r) (γ : Fin J → ℝ) :
    Prop where
  /-- Comparison for activator (low) and auxiliary. -/
  activate {p q : Packet N d} (hm : p.Match q L n) :
    Close (err L)
      (fun (x : W N d J × K.Y n) t =>
        (bin B p x.1, K.read (shear K ω γ p x.1 x.2) t))
      (fun x t =>
        (bin B p x.1, K.read (shear K ω γ q x.1 x.2) t))
  /-- Comparison for working (low) and auxiliary. -/
  replace {p q : Packet N d} (hm : p.Match q L n)
      {V : Type} [Finite V] (v : V → Fin J → ℤ)
      (hv : ∀ x j, |(v x j : ℝ)| ≤ N / Real.exp L ^ 100) :
    Close (err L)
      (fun (x : V × W N d J × K.Y n) t =>
        (mask p x.2.1 (v x.1), K.read (shear K ω γ q x.2.1 x.2.2) t))
      (fun x t =>
        (mask p x.2.1 (v x.1), K.read (literal K γ (p.B ω) (v x.1) x.2.2) t))
  /-- Rotation comparison, with an auxiliary output `a` (can take mask).
  Here the input V can include W. -/
  rotate {p : Packet N d} (hp : p.Bounded L)
      {U b} (hr : Rotates n U (p.B ω) b)
      {V S : Type} [Finite V] (a : V → S) (v : V → Fin J → ℤ)
      (hv : ∀ x j, |(v x j : ℝ)| ≤ N / Real.exp L ^ 100) :
    Close (err L)
      (fun (x : V × K.Y n) t =>
        (a x.1, K.read (literal K γ (p.B ω) (v x.1) ((K.rot U).symm x.2)) t))
      (fun x t =>
        (a x.1, K.read (literal K γ b (v x.1) x.2) t))

end Neg
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
