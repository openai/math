module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Paying coupons in a positive word (Era)

Ambient-wire prices before passing to the ordinary quotient.

A crate has elementary coupons: each pose asks for a particular depth in a
flat quotient. `Pays` means actual capture: even the specified representative
obeys every coupon up to its own unit, uniformly in each tier.
`Full` combines payment with maximizing volume.

We do **not** include charge geometry, or a promise that a nominal tariff
is earned, in these definitions. In particular fees away from the admissible
cone are allowed.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

/-- Crate at one speed. Depth unit `width`, volume unit `unit`,
much smaller coupon volume `mass`. -/
structure Stall (g : Gear) (S : Type*) (B : g.N) where
  Pose : Type
  tier : ℕ → Set Pose
  tag : Pose → S
  seed : Pose → g.c.Cut B
  width : ℝ
  mass : ℝ
  unit : ℝ
  width_pos : 0 < width
  mass_pos : 0 < mass
  unit_pos : 0 < unit

namespace Stall
variable {g : Gear} {S : Type*} {B : g.N} (p : Stall g S B)

/-- Scalar cut on the ambient wire. -/
def slice (d : ℝ) : g.c.Cut B :=
  Depths.D (p.width * d) _

/-- One pose's coupon demand. -/
def bill (a : S → ℝ) (x : p.Pose) : g.c.Cut B :=
  p.seed x ⊔ p.slice (a (p.tag x))

def cash := p.width * p.unit

/-- With spectator wire. -/
def wr (X : g.N) : Stall g S (B ⊗ₒ X) :=
  { p with seed := fun x => g.c.wr (p.seed x) X }

end Stall

variable {I : Type} {U : UFrame I} {g : I → Gear}

/-- Ambient-wire cuts in one epoch. -/
abbrev Plate (g : I → Gear) (B : ∀ i, (g i).N) := ∀ i, (g i).c.Cut (B i)

/-- Coupons for a word over an epoch. -/
structure Crate (U : UFrame I) (g : I → Gear) (S : Type*) (B : ∀ i, (g i).N) where
  stall : ∀ i, Stall (g i) S (B i)

namespace Crate
variable {S : Type*} {B : ∀ i, (g i).N} (p : Crate U g S B)

/-- With spectator. -/
def wr (X : ∀ i, (g i).N) : Crate U g S (fun i => B i ⊗ₒ X i) :=
  ⟨fun i => (p.stall i).wr (X i)⟩

/-- Unit of cost. -/
def cash (i) := (p.stall i).cash

def Limit (x : I → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun i => x i / p.cash i) U.f (𝓝 t)

/-- Inclusion up to negligible cost. -/
def Below (E F : Plate g B) : Prop :=
  p.Limit (fun i => gap (E i) (F i)) 0

/-- Pose-wise capture in the pose's own scale. -/
def Pays (a : S → ℝ) (E : Plate g B) : Prop :=
  ∀ (n : ℕ), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ∀ x ∈ (p.stall i).tier n,
      gap (E i) ((p.stall i).bill a x) ≤ ε * ((p.stall i).width * (p.stall i).mass)

structure Full (a : S → ℝ) (E : Plate g B) : Prop where
  pays : p.Pays a E
  spans (F : Plate g B) : p.Pays a F → p.Below F E

def Deep (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ᶠ i in U.f, (p.stall i).width * t ≤ (g i).c.W

def Room (a : S → ℝ) : Prop :=
  0 ≤ a ∧ ∃ t : ℝ, p.Deep t ∧ ∀ x, a x ≤ t

def Thick (a : S → ℝ) (E : Plate g B) : Prop :=
  ∀ i (t : ℝ), (∀ x, a x ≤ t) → (p.stall i).slice t ≤ E i

/-- Quoted price theorem. -/
def Price (a : S → ℝ) (x : ℝ) : Prop :=
  ∀ E : Plate g B, p.Full a E → p.Limit (fun i => gap ⊤ (E i)) x

/-- Full price exhibits the most economical way to pay. -/
def value (a : S → ℝ) : ℝ :=
  open Classical in
  if h : ∃ t, p.Price a t then h.choose else 0

/-- Coupon-volume and solvency hypotheses.
The affordability of scalar fees suffices for the existence of plates at every fee. -/
structure Healthy : Prop where
  ci : U.CI
  ordered (i : I) : Monotone (p.stall i).tier
  mass : ∃ C, ∀ᶠ i in U.f, (p.stall i).mass ≤ C * (p.stall i).unit
  bound : ∀ n, ∃ C, ∀ᶠ i in U.f, ∀ x ∈ (p.stall i).tier n,
    let Q := ((p.stall i).seed x).quot
    (len _).Flat (g i).c.W Q ∧ len _ Q ≤ (g i).c.W * C * (p.stall i).mass
  solvent (t) : p.Deep t → ∃ (E : Plate g B), p.Pays (fun _ => t) E ∧
    ∃ C, ∀ᶠ i in U.f, gap ⊤ (E i) ≤ C * p.cash i

namespace Sparse
/-- A sparse pose list. -/
abbrev List := ∀ i, Finset (p.stall i).Pose

def Valid (l : List p) : Prop :=
  ∃ n C, ∀ᶠ i in U.f, (∀ x ∈ l i, x ∈ (p.stall i).tier n) ∧
    (l i).card * (p.stall i).mass ≤ C * (p.stall i).unit

def meet (l : List p) (a : S → ℝ) : Plate g B :=
  fun i => (l i).inf fun x => (p.stall i).bill a x
end Sparse

section Blend
variable {B' B'' : ∀ i, (g i).N}
variable {S' : Type*} {S'' : Type*}
variable (p' : Crate U g S' B') (p'' : Crate U g S'' B'')
variable (f : ∀ i, Mor (B i ⊗ₒ B' i) (B'' i))

/-- Product certificate: every pose bill is rectangular for a matched
pair of poses in the factors. (Only the kernel inclusions required.) -/
structure BlendAt (R : S → S' → S'' → Prop) : Prop where
  width : ∀ᶠ i in U.f,
    (p.stall i).width = (p''.stall i).width ∧ (p'.stall i).width = (p''.stall i).width
  mass : ∃ C, ∀ᶠ i in U.f, (p.stall i).mass * (p'.stall i).mass ≤ C * (p''.stall i).mass
  poses : ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ z ∈ (p''.stall i).tier n,
    ∃ x ∈ (p.stall i).tier m, ∃ y ∈ (p'.stall i).tier m,
      R ((p.stall i).tag x) ((p'.stall i).tag y) ((p''.stall i).tag z) ∧
      (g i).c.Leads ((g i).g.rect ((p.stall i).seed x) ⊤)
        (f i) ((p''.stall i).seed z) ∧
      (g i).c.Leads ((g i).g.rect ⊤ ((p'.stall i).seed y))
        (f i) ((p''.stall i).seed z)

abbrev Blend (q : Crate U g S B') (r : Crate U g S B'') (h : ∀ i, Mor (B i ⊗ₒ B' i) (B'' i)) :=
  p.BlendAt q r h fun x y z => x = z ∧ y = z

end Blend

end Crate

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
