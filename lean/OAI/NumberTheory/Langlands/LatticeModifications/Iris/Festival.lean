module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Kindled
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Filament
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope

/-!
# Festival licence

Inputs for visibility lift, using literal marked wires.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Supply Peak Filter
open scoped Topology

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {s : Station I}
  {Z C : Type}

structure Festival (A : Atlas s h) (Z C : Type) where
  x : Booklet h A.b Z
  y : Booklet h A.b Z
  z : Booklet h A.b (Z × Z)
  S : Finset ℕ
  T : Finset ℕ
  /-- Input ray. -/
  H : Qty
  /-- Increment width. -/
  u : Qty
  /-- Satellite width. -/
  v : Qty
  ux : ℝ
  vy : ℝ
  g : Country Z C
  Ω : C
  μ : C → ℝ
  K : ℝ
  mass : ℝ
  a : ℕ → ℝ
  τ : ℕ → ℝ
  target : ℕ → C → Bool → Fee (Z × Z)
  safe : Fee Z → Prop

namespace Festival

variable {A : Atlas s h}
variable (w : Festival A Z C)

def aperture (n : ℕ) (b : Bool) := if b then w.a n + A.W / w.τ n else w.a n

abbrev fee (n : ℕ) (c : C) (b : Bool) := w.g.mark c (w.aperture n b) (w.τ n)

def nominal (n : ℕ) := w.g.mass w.Ω (w.a n)

variable (q : Call I)

abbrev V : Filament I := ⟨q.delta w.S,Slots.markers q.v w.S,w.u⟩

abbrev Y : Filament I := ⟨q.full w.T,Slots.markers q.m w.T,w.v⟩

abbrev early : Filament I := ⟨q.earlySat w.T,Slots.markers q.v w.T,w.v⟩

abbrev R (F : Filament I) := F.pair (w.V q) F.m

abbrev CallOK := q.AmberCall s w.S w.T w.u w.v

structure RootOK (F : Filament I) (r : ℚ) : Prop where
  pos : 0 < r
  width : F.x = r • w.H
  marker : Slots.markers q.m w.S = F.m
  red : F.Red (s.onSlots w.S)
  fresh : ∀ᶠ i in s.U.f, Disjoint (F.a i) ((w.V q).a i)

abbrev join (F : Filament I) := A.joint w.z (w.R q F) (w.Y q)

variable (n : ℕ)

def mask (F : Filament I) (c : C) (b : Bool) :=
  (w.join q F).pay (w.fee n c b)

variable (pilot : C → Stencil Z)

abbrev seed : LiftSeed Z C A.d where
  a := w.a n
  T := w.τ n
  W := A.W
  y := w.vy
  v := w.ux
  Y := A.wire (w.Y q)
  V := A.wire (w.V q)
  Ym := A.wire (w.early q)
  sat := A.fee w.y (w.Y q)
  inc := A.fee w.x (w.V q)
  alt := A.fee w.y (w.early q)
  trial := A.joint w.z (w.V q) (w.early q)
  safe := w.safe
  pilot := pilot

variable [GeneralizedBooleanAlgebra C]

set_option backward.isDefEq.respectTransparency.types false in
structure Decked (F : Filament I) (r : ℚ) : Prop where
  ready : LiftReady w.g (w.seed q n pilot) r (A.fee w.x F) (A.fee w.x (w.R q F))
    (w.join q F) (A.mul F (w.V q) (w.R q F))
  offset (c : C) :
    let Q := A.wire (w.R q F) * A.wire (w.Y q)
    Q.Below (Q.delay A.W (w.mask q n F c false)) (w.mask q n F c true)
  close (c : C) (b : Bool) :
    (A.wire (w.R q F) * A.wire (w.Y q)).Close
      ((w.join q F).pay (w.target n c b)) (w.mask q n F c b)
  null (c : C) (hc : w.μ c = 0) (b : Bool) :
    (A.wire (w.R q F) * A.wire (w.Y q)).Close ⊤ (w.mask q n F c b)

structure Stall : Prop where
  within : w.nominal n ≤ w.mass
  valid : (w.seed q n pilot).Valid w.g w.K
  deck {F r} : w.RootOK q F r → w.Decked q n pilot F r

structure License : Prop where
  ok : A.Valid
  slots : Bisects s w.S w.T
  sunny : w.g.Sunny w.K
  positive : 0 < w.mass
  nominal : Tendsto w.nominal atTop (𝓝 w.mass)
  stalls (q : Call I) : w.CallOK q → ∀ᶠ n in atTop, ∃ pilot, w.Stall q n pilot

variable (σ : LongBridge.Scope w.μ w.Ω)

abbrev color : Chromatic L σ.R :=
  fun t j b => (w.z.panel A.D.epoch (w.target t.1 (σ.cell j) b)).screen

abbrev Kindles :=
  Kindled s w.S w.T w.H (w.color σ) w.u w.v w.mass

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
