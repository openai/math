module

public import OAI.NumberTheory.Langlands.Arc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cylinder

/-!
# A program at a pitch aperture

We specialize the scalar slot for profile F, obtaining its aperture.
View the orbit of each location from this slot at a chosen anchor band.
This gives a ray of tags (one per pitch); the program chooses a coefficient
cut based on the ray. It thus draws a cut in the aperture, using the
partition into panes according to the ray.

Here are just the definitions. For a finite-span pixel, at a good prime
and under the raw and pane laws, these masks indeed form an orbital
partition of a slot whenever each location in it sees the anchor somewhere
on its orbit. See sister files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith}

namespace Seat

variable {K : Sky} (k : Seat R K)

/-- Conjugator picking out this evaluation (at a good prime). -/
def castMember (p : Nat.Primes) (e : k.P.Eval p) : K.G :=
  Classical.epsilon (fun x => k.m.alpha p e = K.disp p 1 x)

/-- Static cut in a window. -/
def still (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (x : C.Cutᵒᵈ) : k.Acut C w p a b :=
  k.sp C w p a b (k.st C w x)

end Seat

namespace Pitch

/-- The slot can see the anchor arc: a.e. on its support, we are in some
integral pitch translate. -/
def Watches (K : Sky) (p : Nat.Primes) (d : Arc) (F : Profile K.G) : Prop :=
  ∀ᵐ z ∂K.κ, F z ≠ 0 → ∃ i, z.1.toAdd ∈ (pitched p d i).region

variable (g : Geo) (k : Seat R g.K)

/-- The ray of this orbit through d is τ. -/
def curtain (p : Nat.Primes) (d : Arc) (τ : Ray g) : k.Mask p :=
  fun e => {z | Visits p d τ (k.castMember p e) z}

open Classical in
/-- Apply a script at a chosen pitch anchor d. Window endpoints in
**primal** coordinates (so emitter interval [-b,-a]). -/
def program (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (d : Arc) (F : Profile g.K.G) (x : Ray g → C.Cutᵒᵈ) :
    k.Acut C w p a b :=
  if _ : Finite (Rays g p d) then
    letI := Fintype.ofFinite (Rays g p d)
    Finset.univ.sup fun τ : Rays g p d =>
      k.still C w p a b (x τ) ⊓ k.pane C w p a b F (curtain g k p d τ)
  else ⊥

end Pitch
end OAI.NumberTheory.Langlands.GaloisReciprocity
