module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMPoint

/-!
# Positive CM channels

We split the comparison into pointwise shift estimates and absorption
into additive noise. Also package the shear comparisons for packing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos

variable {r d N n J : ℕ}

/-- Small shift on Z. -/
def SmallZ (L : ℝ) (z : Z N J) : Prop :=
  ∀ j, ∃ a : ℤ, |(a : ℝ)| ≤ Real.exp L ^ 20 ∧ z j = a

/-- Small shift on W. -/
def SmallW (L : ℝ) (w : W N d J) : Prop :=
  ∀ l j, ∃ a : GaussianInt, ‖(a : ℂ)‖ ≤ Real.exp L ^ 20 ∧ w l j = reduceTint N a

/-- Projection. -/
def trace (w : W N d J) : Z N J :=
  fun j => ∑ l, (w l j).re

/-- Shift of W, controlled by y. -/
def push (K : YKit r) (ω : Tone d r) (θ : Fin J → ℝ)
    (p : Packet N d) (y : K.Y n) : W N d J :=
  fun l j =>
    let z : ℂ := (N * θ j) * p.α l * ∑ i, ω l i * K.point y i
    (↑((p.β l)⁻¹) : Tint N) * ⟨⌊z.re⌋, ⌊z.im⌋⟩

/-- Desired shift of Z. -/
def literal (N : ℕ) (K : YKit r) (θ : Fin J → ℝ)
    (a : Vec r) (y : K.Y n) : Z N J :=
  fun j => ⌊N * θ j * (a ⬝ᵥ K.point y)⌋

/-- Shift estimates. -/
structure Estimates (N n : ℕ) (K : YKit r) (L : ℝ) (ω : Tone d r) (θ : Fin J → ℝ) :
    Prop where
  /-- For activator (high) and auxiliary, the two shifts through the same packet. -/
  activate {p q : Packet N d} (hm : p.Match q L n)
      (y : K.Y n) :
    SmallW L (q.paint (push K ω θ q y) - q.paint (push K ω θ p y))
  /-- For working (high) and auxiliary, `Z - trace (paint W)` approximately fixed. -/
  replace {p q : Packet N d} (hm : p.Match q L n)
      (y : K.Y n) :
    SmallZ L (literal N K θ (q.A ω) y - trace (q.paint (push K ω θ p y)))
  /-- After rotation. -/
  rotate {p : Packet N d} (hp : p.Bounded L)
      {U a} (hr : Rotates n U (p.A ω) a) :
    Usual (err L) (fun y : K.Y n =>
      SmallZ L (literal N K θ (p.A ω) ((K.rot U).symm y) - literal N K θ a y))

/-- Finite noise with injective shift increments. -/
structure Noise (A : Type) where
  D : Type
  [finite : Fintype D]
  [nonempty : Nonempty D]
  jitter : D ↪ A

attribute [instance] Noise.finite Noise.nonempty

namespace Noise

variable {A : Type} [AddCommGroup A]

def read (q : Noise A) (x : A) (t : q.D) : A :=
  x + q.jitter t

/-- Shift absorption up to output relabelling controlled by side information. -/
structure Stable (q : Noise A) (L : ℝ) (S : A → Prop) : Prop where
  close {X : Type} [Finite X] (f g : X → A)
      (ε : ℝ) (h : Usual ε (fun x => S (f x - g x))) :
    Close (err L + ε) (fun x => q.read (f x)) (fun x => q.read (g x))
  close_offset {X Y : Type} [Finite X] (a : X → Y) (f g : X → A) (o : Y → A)
      (ε : ℝ) (h : Usual ε (fun x => S (f x - g x - o (a x)))) :
    Close (err L + ε) (fun x t => (a x, q.read (f x) t)) (fun x t => (a x, q.read (g x) t))

/-- Shear estimate for a narrow/wide pair of noises. -/
def Shear (q q' : Noise A) (L : ℝ) (S : A → Prop) (T : A → A) : Prop :=
  ∀ {X : Type} [Finite X] (x y z : X → A),
    (∀ a, S (z a - y a - T (x a))) →
    Close (err L)
      (fun a (t : q.D × q'.D) => (q.read (x a) t.1, q'.read (y a) t.2))
      (fun a (t : q.D × q'.D) => (q.read (x a) t.1, q'.read (z a) t.2))

end Noise

/-- Pair of noises (indexed by false = narrow, true = wide). -/
structure Kit (N d J : ℕ) where
  w : Bool → Noise (W N d J)
  z : Bool → Noise (Z N J)

/-- Kit estimates. -/
structure Kit.Good (P : Kit N d J) (L : ℝ) : Prop where
  card_w (i) : (Nat.card (P.w i).D : ℝ) ≤ (Real.exp L ^ 101) ^ (2*d*J)
  card_z (i) : (Nat.card (P.z i).D : ℝ) ≤ (Real.exp L ^ 101) ^ J
  stable_w (i) : (P.w i).Stable L (SmallW L)
  stable_z (i) : (P.z i).Stable L (SmallZ L)
  shear_z : (P.z false).Shear (P.z true) L (SmallZ L) id
  shear_w (g : Fin d → GaussianInt) (hg : ∀ l, ‖(g l : ℂ)‖ ≤ Real.exp L) :
    (P.w false).Shear (P.w true) L (SmallW L)
      (fun w l j => reduceTint N (g l) * w l j)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos
