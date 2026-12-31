module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Debit
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Skewer
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Jets
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume

/-!
# Staff pricing: public output

On the licensed Jubilee (at Booth of Mandate). XY station and X,Y order as given,
b indicates active slot (false=X).
Aperture h arbitrary positive rational.
See `Sleeve.Rail` for normalization on stock.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Wall Supply Mandate Sleeve
set_option autoImplicit false
open AG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Flume
open LongBridge Lighthouse Rees

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}
    [Flume]
    [Serre.Available.{0}]
    (j : Jubilee P) (r : Cab M P) (a : Staff M)

namespace Fiat

abbrev left : Sail j.e (j.port r a) := ⟨j.H.price false j.X,false⟩
abbrev right : Sail j.e (j.starboard r a) := ⟨j.H.price true j.Y,true⟩
abbrev office := booth (j.Q r) (left j r a) (right j r a)

abbrev rig (b : Bool) : j.H.D.Rig := if b then j.Y else j.X

abbrev castRay (b : Bool) :
    (j.H.counter b (rig j b)).Yaw → (Seat.arm (j.port r a) (j.starboard r a) b).P.Yaw :=
  match b with
  | false => id
  | true => id

/-- Total span (before applying clock sign convention). -/
abbrev total (P : Site l y) (X Y : Qty) : S.clock.Panel → ℝ :=
  P.span P.X (qr (P.X.pack X)) + P.span P.Y (qr (P.Y.pack Y))

/-- Usable flare at any stencil.
Toll needs `Ready` at *some* Reservoir; other fields universal. -/
structure Flame {q : l.Quake} {b : q.Balanced false}
    (f : (q.oneShape false b).Flare) : Prop where
  ready : ∃ r, f.Ready r
  tour : f.Tour
  jets : f.Jets
  tips : f.form.Tips f.m

/-- Staff issuance for earnings in aperture.

No Slot calibration hypotheses here. The ray must match this unilateral
market's price (thus the same n on both margins of each step d).
-/
structure Activated : Prop where
  rail {f : j.T.path.air.shape.Flare} (flame : Flame f)
    {b : Bool} {ray : ℚ → (j.H.counter b (rig j b)).Yaw}
    {c : f.Seal j.H.D.A.D} {n : ℕ+} {U : Set j.H.D.A.D.Stone} {e}
    (price : f.Prices c n U (rig j b) e)
    (clopen : IsClopen U)
    (cost : ∀ z, (j.H.counter b (rig j b)).costs.cost (qr (ray z)) = (z : ℝ) • e)
    {d : ℚ} (pos : 0 < d)
    (reserve : r.W ≤ (d : ℝ) * (n:ℕ) * j.H.D.stamp.depth)
    {h : ℚ} (hh : 0 < h) :
    Rail ((office j r a).bourse j.Ω) (j.duo r a)
      (Lighthouse.lease (j.envelope r a.z)) h d b
      (castRay j r a b ∘ ray) (fun X Y z =>
        let u := total P X Y
        Worth.mass j.Ω j.Ω * (gross P.s h u -
          debit f.toBrocade ((l.setting Unit).legVol U) P.s.w h u z))

end Fiat
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
