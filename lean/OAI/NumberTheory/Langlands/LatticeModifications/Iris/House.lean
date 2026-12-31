module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Atlas.Story

/-!
# House prospectus

Given a chosen vista and rays, inputs to assemble for actual activations.

* Standing: economy in good order; slot pairs at each year; common
  displacement stories; earnings are safe.
* Awards: at ray widths, root and satellite fees earn at the claimed
  rates; covers at the satellite; contact beats suffice; PG sunny.
* Crossings: horizontal fee-blending and price RAM; EW.
* Clearance: for jointly admissible parameters in the lift there are
  additionally sweep estimates at zero base and on the increment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Worth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}

open PIT Custodian Supply Filter

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {r : PIT.Station I} {A : Atlas r h}
  {e : Eagle s Ω}


structure House (A : Atlas r h) (e : Eagle s Ω) where
  x : Booklet h A.b s.q.Pair
  y : Booklet h A.b s.q.Pair
  z : Booklet h A.b s.Pair
  safe : Fee s.q.Pair → Prop

namespace House

abbrev lx (s : Spire l) : Finset ℕ := {s.x}
abbrev ly (s : Spire l) : Finset ℕ := {s.y}

variable (w : House A e)

structure Standing : Prop where
  eagle : e.Valid
  valid : A.Valid
  split : A.Split (lx s) (ly s) w.x w.y w.z
  story : A.Story e w.z w.safe
  safe (a : e.P.O.Fee) : e.P.O.Valid a → w.safe (here s e.P a)

variable (v : Vista e) (H J : Qty)

/-- All rational widths. -/
structure Awards : Prop where
  sunny : v.g.Sunny v.b.k
  root {x : ℚ} {F} : 0 < x → Filament.Red F (r.onSlots (lx s)) →
    F.x = x • H → (A.fee w.x F).Root v.g x
  satellite {y : ℚ} {G} : 0 < y → Filament.Red G (r.onSlots (ly s)) →
    G.x = y • J → (A.fee w.y G).Satellite v.g y
  beats {x y : ℚ} {F G m} : 0 < x → 0 < y →
    Duet r (lx s) (ly s) F G m → F.x = x • H → G.x = y • J →
    ∀ f g, Fair f → Fair g → v.g.sufficient f g →
      (A.wire F * A.wire G).Below ((A.joint w.z F G).pay f) ((A.joint w.z F G).pay g)

/-- Horizontal multiplication test instance. -/
structure Route (x y : ℚ) (F G : Filament I) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  root : F.Red (r.onSlots (lx s))
  add : G.Red (r.onSlots (lx s))
  total : (F.pair G F.m).Red (r.onSlots (lx s))
  fits : Fits (r.onSlots (lx s)) F.a F.m G.a
  width : F.x = x • H
  plus : G.x = y • H

structure Trades (x y : ℚ) (F G : Filament I) : Prop where
  blend : (A.fee w.x F).Blends (A.fee w.x G) (A.fee w.x (F.pair G F.m)) (A.mul F G _)
  wins {f g} : Fair f → v.g.paid x f → v.g.Shifted ((y : ℝ)/2) g →
    (A.fee w.x F).Wins (A.fee w.x G) (A.fee w.x (F.pair G F.m)) (A.mul F G _) f g

structure Crossings : Prop where
  trades {x y : ℚ} {F G} : Route (s := s) (r := r) H x y F G →
    w.Trades v x y F G
  switch {a : ℚ} (ha : 0 < a) (q : Call I) :
    q.AmberCall r (lx s) (ly s) (a • H) (a • J) →
    (A.fee w.x ⟨q.delta (lx s),Slots.markers q.v (lx s),a • H⟩).Switches
      (A.fee w.y ⟨q.full (ly s),Slots.markers q.m (ly s),a • J⟩)
      (A.fee w.y ⟨q.earlySat (ly s),Slots.markers q.v (ly s),a • J⟩) w.safe

set_option backward.isDefEq.respectTransparency.types false in
/-- Sweeps and null cells at the challenged aperture. -/
structure Drains (a δ : ℚ) (F G : Filament I) : Prop where
  sweeps (g : e.P.O.Fee)
    (hg : g = 0 ∨ e.P.O.Live (((δ:ℝ)/2) • v.u) g) :
    (A.joint w.z F G).Sweeps v.g (here s e.P g) a
  null (c : Mask S) (hc : Worth.mass Ω c = 0)
    {u T : ℝ} (hu : 0 < u) (le : u ≤ a) (ht : 0 < T) :
    (A.wire F * A.wire G).Close ⊤ ((A.joint w.z F G).mask v.g c u T)

structure Clearance (a δ : ℚ) : Prop where
  pos : 0 < a
  margin : v.b.k * a ≤ δ
  drains {x : ℚ} {F G m} : δ ≤ x →
    Duet r (lx s) (ly s) F G m → F.x = x • H → G.x = δ • J →
    w.Drains v a δ F G

end House
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
