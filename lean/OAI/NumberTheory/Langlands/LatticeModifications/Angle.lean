module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map.Good.CounterPass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map.Yaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Sync
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Fitting a deposit on bare years
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Pillar Supply Emission Filter Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {R : Roster} {S : Wall.Shape R}

namespace Emission.Years

variable (x : Years K T)

abbrev Wide := (i : I) → Lamp (x i).bench

def wide (p : x.Wide) (m : T.Records) : Viewer (x.machine m) :=
  ⟨p, fun _ => ()⟩

def widthReel (b : x.Buttons) (m : T.Records) (D : Type) :
    Teller.Reel (x.machine m) D :=
  ⟨fun _ _ i => b i (m i)⟩

end Emission.Years

namespace Teller.Deposit

variable {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide} {Q : Counter S F}

variable (D : Deposit (m.station U F) (x.wide p m) Q)

structure Fits (b : x.Buttons) (n : ℕ → ℕ) : Prop extends D.Posted where
  ci : U.CI
  age : ∃ d, x.Age U b n d F m
  dim : D.orchard.dim = F.light n
  aboard : Aboard (m.station U F) (x.wide p m).lamp
  floor : unitFloor (m.station U F) (x.wide p m).lamp
  shade : ∃ s : Shades (x.wide p m).lamp (x.viewer m).lamp, s.Sound (m.station U F)
  width (w) : F.White w →
    (x.widthReel b m Q.Yaw).Reliable D.award (m.station U F) w 0

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Two legs of a counter comparison

One face grows, records may also; a common lower counter
quotes prices that can be seen both at the earlier paid tester
and the later one.

We fix here our input criterion.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Pillar Supply Emission Wall

namespace Wall.Counter.Map

variable {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {F G : Face}
    {P : Counter S F} {Q : Counter S' G}

structure Incl (f : Map P Q) : Prop where
  good : f.Good
  face : F ⊆ G
  base : f.base = F.extendTo G

namespace Incl

open Lab

variable {f : Map P Q} (h : f.Incl) (p : P.Healthy) (q : Q.Healthy)

include p in
theorem pass : P.dir.Pass Q.dir (F.route G) (h.good.deskHom q) := by
  rw [Face.route, ← h.base]
  exact h.good.pass p q

include h

lemma lit : f.Lit := by
  intro w _ ne e
  rw [wd,h.base,Face.rx_extendTo] at e
  have z := F.extend_extendTo h.face w
  rw [e, map_zero] at z
  apply ne
  rw [← F.pack_extend w,← z,map_zero]

include q

theorem mat_label {x} (s : F.supports x) (a : P.Yaw) :
    f.mat (P.ledger.label x a) = Q.ledger.label x (f.yaw a) := by
  change f.mat (P.costs.pair _) = Q.costs.pair _
  rw [h.good.mat_pair q, h.base, s.extendTo_pack]

theorem live {x a} (l : P.ledger.live x a) :
    Q.ledger.live x (f.yaw a) := by
  rw [P.live_iff] at l
  rw [Q.live_iff, ← h.mat_label q l.1, ← h.good.qr_mat q]
  exact ⟨l.1.mono h.face, h.good.live q h.lit l.2⟩

end Incl
end Wall.Counter.Map

namespace Teller

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

structure Angle (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (f : Counter.Map C P) (g : Counter.Map C Q) : Prop where
  center : C.Healthy
  left : f.Incl
  right : g.Incl
  growth : ∃ r, Theme.Records.Augment U F m G n r
  sync (w a) : C.ledger.live w a →
    Deposit.Sync (M := x.machine m) (R := (x.machine n).R)
      D E w (f.yaw a) (g.yaw a)

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
