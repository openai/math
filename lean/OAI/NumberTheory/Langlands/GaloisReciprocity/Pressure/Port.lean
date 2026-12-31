module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root

/-!
# Abstract slot-port and ticket service
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections Annuli EN
open scoped _root_.NumberField Classical

/-- Each letter of a patch has a color and a tag. Common left log
frequency and common amplitude. Distances and row sum in relative
units. -/
structure Patch (F : GField) (Z I : Type) where
  x : ℝ
  amp : ℝ
  g : I → F.G
  tag : I → Z
  d : I → I → ℝ
  δ : ℝ

structure Port (p : Nat.Primes) (F : GField) (ι W : Type)
    [Fintype ι] [AddCommGroup W] [Finite W] where
  a : Arena
  w : ℝ
  copies : ℕ
  venue : Venue p
  addr : F →+* Cp p
  slot : Profile F.G → a.A
  ink : Marker.Tag ι W → Score a.B

def grain (F : GField) (ℓ : ℝ) := ℓ / F.d

/-- Slope at the left edge, including one log factor. -/
def scale (p : Nat.Primes) (x : ℝ) := Real.exp x * Real.log (p : ℕ)

variable {p : Nat.Primes} {F : GField} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  {I : Type}

namespace Patch

variable {Z : Type} (k : Patch F Z I)

def rod (p : Nat.Primes) := k.amp * scale p k.x
def u (ℓ : ℝ) := k.amp * grain F ℓ

def rail (ℓ : ℝ) (i : I) (z : ℝ) :=
  Price.leg k.x ℓ (k.g i) (k.amp * z)


abbrev RootSpace (p : Nat.Primes) := Tilt p (Cp p)

/-- Arithmetic part of a wave voucher. -/
structure Roots (σ : F →+* Cp p) (z : I → RootSpace p) (π : 𝓞 F) (n : ℕ) : Prop where
  uniform i : AinfOrder.Uniform (Mixed.σ σ (k.g i)) π n
  congr i j (y : 𝓞 F) : ‖Mixed.σ σ (k.g i) y - Mixed.σ σ (k.g j) y‖ < 1
  sharp i : (z i).sharp = Mixed.σ σ (k.g i) π

end Patch

namespace Port

open Patch

variable (P : Port p F ι W) (k : Patch F (Marker.Tag ι W) I)

def boat (ℓ : ℝ) : Rowboat P.a I where
  u := k.u ℓ
  σ := k.rod p
  rail i t := P.slot (k.rail ℓ i t)
  mark i := P.ink (k.tag i)
  d := k.d
  δ := k.δ

abbrev StateSpace := State P.venue.geo (Lab.ofFinite (Fin P.copies → ι → W))

def raw (i : I) : ℝ → P.StateSpace :=
  (k.tag i).amp _ _

/-- Requirements on the wave ticket. -/
structure Valid [Fintype I] (T H D C η : ℝ)
    (h : ℝ) (z : I → RootSpace p) (t : Ticket (RootSpace p) I P.StateSpace) : Prop where
  h_pos : 0 < h
  roots : ∃ π n, k.Roots P.addr z π n
  ticket : t.Valid p h T z (fun _ => k.δ) (k.rod p) (P.raw k) C η D

  dom : ∀ i, ∀ x ∈ t.market.dom, x 0 = ‖z i‖
  admits : ∀ j, j ≤ t.market.top → ∀ x ∈ t.market.dom, P.venue.admits x (t.passive j)
  outside i : ∑ j with t.plate j ≠ t.plate i, k.d i j ≤ 2*H

/-- Can issue a wave ticket. -/
def Voucher [Fintype I] (T H D C η : ℝ) : Prop :=
  ∃ h z t, P.Valid k T H D C η h z t

variable {P k}

/-- Mesh, pricing parameters and geometry bounds. -/
structure Checkout [Fintype I] (P : Port p F ι W) (k : Patch F (Marker.Tag ι W) I)
    (r : Round) (rate ρ ℓ : ℝ) (R H D ε η C : ℝ) : Prop where
  voucher : P.Voucher k r.T H D C η
  mesh : Mesh R H D ε η C r.T r.N
  clip : Clip r.f R η
  eta : 0 < η
  cap : 0 < C
  amp : 0 < k.amp
  len : 0 < ℓ
  short : ℓ ≤ Real.log (p : ℕ)
  wide : k.u ℓ * r.Q < P.w
  curve : (ρ - 1) * k.δ * r.Q^2 ≤ ε
  pay : 2 * (D + 2*ε) ≤ rate

/-- Port service: wave vouchers guarantee insurance in deep balanced windows. -/
def Serves (P : Port p F ι W) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {k : Patch F (Marker.Tag ι W) I}
    {r rate ρ ℓ R H D ε η C},
  P.Checkout k r rate ρ ℓ R H D ε η C →
    ∀ {w}, (P.boat k ℓ).Balanced ρ r.T w → k.rod p * C * r.Q ≤ w.val →
      (P.boat k ℓ).Insured ρ r.T r.N r.f rate w

end Port

lemma grain_pos (F : GField) {ℓ : ℝ} (h : 0 < ℓ) : 0 < grain F ℓ :=
  div_pos h (by exact_mod_cast F.d_pos)

lemma logP_pos (p : Nat.Primes) : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

lemma scale_pos (p : Nat.Primes) (x : ℝ) : 0 < scale p x :=
  mul_pos (Real.exp_pos _) (logP_pos p)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
