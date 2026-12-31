module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Plot.Powder
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Dispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Start

/-!
# Prelude: the chamber and economics conclusions uniformly on the cab

A high interface. This lists our claims over every heading, plot,
and arbitrary jubilee roles simultaneously. Besides the economic
conclusions of the plot (Powder) we provide a slate-backed dawn
and the apparatus on post wages. No assumptions on role placement
beyond validity; this allows users to align poses with their custodian
roles or legacy applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak Lighthouse
variable [Serre.Available.{0}] {I : Type} {M : Machine I}

namespace Jubilee

variable (j : Jubilee P) (r : Cab M P) (a : Staff M)

abbrev sailX : Sail j.e (j.port r a) :=
  ⟨j.H.price false j.X,false⟩

abbrev sailY : Sail j.e (j.starboard r a) :=
  ⟨j.H.price true j.Y,true⟩

abbrev booth :=
  Lighthouse.booth (j.Q r) (j.sailX r a) (j.sailY r a)

abbrev bourse :=
  Lighthouse.bourse (j.Q r) (j.sailX r a) (j.sailY r a)

structure Wages (j : Jubilee P) (r : Cab M P) (c : Census) (a : Staff M) : Prop where
  start : r.Start c
  valid : a.Valid r.U
  powder : j.Powder r c
  route : j.Route
  pilot : j.Pilot r a
  launch : Launched (j.Q r) P.feather j.prices (j.sailX r a) (j.sailY r a) (j.duo r a)
  radiance : Radiance (j.Q r) P.feather.paint (j.sailX r a) (j.sailY r a) (j.duo r a) (j.envelope r a.z)

variable {j r a} {c : Census}

lemma Wages.chest (w : j.Wages r c a) : r.Chest j.H :=
  w.start.chest _ w.powder.head

variable (e : j.Powder r c) (u : r.Chest j.H)
include e u

lemma reinsX : (j.Q r).Reins (v := j.arena r a.z) (j.sailX r a).π
    false (j.portCaller r a) :=
  u.reins false j.X a.x j.L.hx a.z j.R j.m j.T j.σ e.receives.vetted.bonus

lemma reinsY : (j.Q r).Reins (v := j.arena r a.z) (j.sailY r a).π
    true (j.starboardCaller r a) :=
  u.reins true j.Y a.y j.L.hy a.z j.R j.m j.T j.σ e.receives.vetted.bonus

end Jubilee

structure Cab.Prelude (r : Cab M P) (c : Census) (g : Sovereign) : Prop
    extends r.Start c where
  powder (q : Plot P) : q.Approved c g → q.Powder r c
  wages (j : Jubilee P) : j.Valid c g → ∀ a : Staff M, a.Valid r.U → j.Wages r c a

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
