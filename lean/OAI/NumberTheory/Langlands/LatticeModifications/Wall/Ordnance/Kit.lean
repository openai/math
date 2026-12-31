module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Riff

/-!
# Unary kit

Receipt-coupon output under a thermal reserve condition. Here
`M` is worker income (the worker stamp charge),
`L` the reserve width, `d` a small vertical correction to
decode the width,
and `H` a left width used for measuring wells. Thus `L-cl d`
should have enough heat for small parts of `M` and `H`.

Measurements in vertical units; `u` is the currency unit.
Choose compact (or otherwise desirable) label windows to make
the deficit small. We can choose the slope after choosing windows;
one hierarchy of canvassing scales permits this. We can choose
`u` arbitrarily small after the slope **and canvas** are fixed.
The guard fee (above `d`) is the specified slope times the sum
of wells with cap `t = duration * u`. At any active point
this sum is charging the full `t`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG Farm Insertion Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {X : A.Rig}
  {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]

/-- A living print pays the smoke-adjusted award; here is its
grid target fidelity. -/
structure Fidelity {b : Baste I} {Y : A.Rig}
    (f : Y.farm.Print b.knot)
    (w : Bean X.Fingers Unit I) (u : ℝ)
    (e : X.Arrow Y) : Prop where
  active (k z) : z ∈ f.region k →
    k.colors = (b.grid w u (e.drop z)).close b.c.τ
  share (k z) : z ∈ f.hall →
    z.eval f.top - z.eval (f.tip k).apex =
      u * ∑ j ∈ k.paid, (b.grid w u (e.drop z)).bid j

/-- A well fee tells the wells with cap t (vertical). -/
structure Welled (r : Riff X) (p : Album A) (U : r.Labels) (t : ℝ)
    {Y : A.Rig} (g : Y.Notes) : Prop where
  admissible : 0 < t ∧ Till.Cash t ∧ t ≤ r.bound
  tells : ∃ d : Fin r.length → Y.Notes,
    (∀ i, p.tells Y (d i) (r.basin U t i)) ∧ g = ∑ i, d i
  range (z : Y.Fingers) : z.eval g ∈ Set.Icc 0 t

/-- Full physical/geometric backing.
`f` is the print, `g` the well fee (before multiplying by slope `a`).
`v` is the award (with waste already subtracted). -/
structure Ticket (r : Riff X) (p : Album A) (U : r.Labels)
    (w : Bean X.Fingers Unit I) (L : X.Chord) (d : X.Notes)
    (a t u v : ℝ)
    {b : Baste I} {Y : A.Rig} (e : X.Arrow Y) (g : Y.Notes)
    (f : Y.farm.Print b.knot) : Prop where
  valid : f.Valid (u * b.κ) (e.chime L) (e.transplant.fee d + a • g)
  award : f.Award (u * b.κ) (p.crop Y) (e.chime L) v
  matches' : Fidelity f w u e
  well : Welled r p U t g
  hit (z) : z ∈ f.hall → z.eval g = t
  bound (z : Y.Fingers) :
    z.eval f.top ≤ z.eval (e.transplant.fee d) + u

structure Thermal (L : X.Chord) (d : X.Notes) (M H : X.Chord) : Prop where
  nonneg (x : X.Fingers) : 0 ≤ x.eval d
  hot : L - X.farm.cl d ∈ X.farm.special.gd.weak
  spare : ∃ η : ℝ, 0 < η ∧ L - X.farm.cl d - η • M ∈ X.farm.special.gd.weak
  fuel : ∃ η : ℝ, 0 < η ∧ L - X.farm.cl d - η • H ∈ X.farm.special.gd.weak

structure PaidCrop (p : Album A) : Prop where
  detailed (Y) : (p.crop Y).Detailed
  dim (Y) : (p.crop Y).dim = S.dim
  gross {X Y : A.Rig} (e : X.Arrow Y) (M : X.Chord) :
    (p.crop Y).gross (e.chime M) = (p.crop X).gross M

/-- Window deficit tolerance recipe.
`P` and `spread` are requested by meter users to admit guaranteed depth
and to separate tax amounts. `v` is the net award. -/
def Kit (r : Riff X) (p : Album A) (w : Bean X.Fingers Unit I)
    (L : X.Chord) (d : X.Notes) (P spread v : ℝ) : Prop :=
  ∃ τ, 0 < τ ∧ Till.Cash τ ∧ ∃ maxSlope δ : ℝ, 0 < maxSlope ∧ 0 < δ ∧
  ∀ (U : r.Labels), r.WellRead U → (∀ i, p.μ ((U i)ᶜ) ≤ δ) →
  ∀ a : ℝ, 0 < a → a ≤ maxSlope → Till.Cash a →
  ∃ b : Baste I, b.Sound w spread ∧
    ∀ᶠ u in 𝓝[>] 0, Till.Cash u →
      b.Trial w P u ∧
      ∃ (Y : A.Rig) (e : X.Arrow Y) (g : Y.Notes) (f : Y.farm.Print b.knot),
        Ticket r p U w L d a (τ*u) u v e g f

def KitLaw (S : Shape R) : Prop :=
  ∀ {A : Ordnance S} {p : Album A}, PaidCrop p → A.Klavier →
  ∀ {X : A.Rig} {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    {w : Bean X.Fingers Unit I}, w.Law → w.F.r = S.dim →
  ∀ {M H : X.Chord} {r : Riff X},
    r.Works p w (fun _ => M) H →
  ∀ {L : X.Chord} {d : X.Notes}, Thermal L d M H →
  ∀ {P}, w.K^2 < P → ∀ spread, ∀ ε : ℝ, 0 < ε →
    Kit r p w L d P spread ((p.crop X).gross M - ε)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
