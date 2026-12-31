module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.WorthBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Hot

/-!
# Tuning

Package a desk (a choice of gradient map, asking class, selector
and threshold). Even for many weighted players with different
admissible markers on one booth, we get a uniform tuning dial.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Campaign Filter _root_.Topology AG Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  {a : Airspace s} {P : Dome (l.imprint hΩ) a.fan} {n : ℕ}

abbrev doubledAction {S : Shape (l.roster Unit)} {C : Scene S l.field} :
    MulAction (l.roster Unit).JAll
      (@Scene.Strings (l.roster (Bool × Unit)) S.duo l.field C.duo) := diagonal C

attribute [local instance] imprintAction duoAction doubledAction

variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  {r : Station I l y} {A : Badges} {v : Viewport U}
  {H : Surface (U.Sky (r.poses A)) E} {Z : Finset ℕ} {M : Layout l y Z}
  {k : Mask S}

def sideband (a : Airspace s) (hΩ : Ω.Nonempty) (k : Mask S) :
    letI := (l.imprint hΩ).action
    Lateral (ticketed l Ω k) (l.roster Unit).JAll a.scene.duo :=
  letI := (l.imprint hΩ).action
  { turn := fun g i => g i.2
    cont := continuous_pi fun i => continuous_apply i.2
    shift := fun _ _ => rfl
    stable := fun _ _ h => h
    label := fun g z _ i => Swivel.rotate hΩ g z i _ }

variable (a r A v H M) in
structure Office : Prop where
  axis : Swivel r A a
  slots : A.slots = Z
  hot : r.Hot U A ⊤ v H
  active : M.Active r.v0.tariff U r.v
  rich : H.Rich (r.Home U A)

namespace Office
variable (o : a.Office r A v H M)

abbrev weights := o.axis.weight ⊤

lemma views : o.axis.watch.view.Views Z := o.slots ▸ o.axis.views

abbrev wharf (Ω k) :=
  o.axis.watch.wharf r A o.views o.slots a.scene.duo (ticketed l Ω k) .ord M v H

lemma rich_wharf : H.Rich ((o.wharf Ω k).registry.country U) :=
  o.rich.subset o.axis.country

lemma fluent (n) :
    Fluent r A v H o.axis.watch o.axis.views (Dome.lamp (a.season n) o.weights)
      (ticketed l Ω k) (l.imprint hΩ).plaques :=
  o.hot.lateral o.axis.seen (o.axis.matched _) (a.sideband hΩ k)

end Office

namespace Desk
variable (q : a.Desk P)

abbrev port (n : ℕ) (k : Mask S) :=
  (ticketed l Ω k).port (q.booth n) (VG l.field.K)

variable [Roofs]
variable {t ε : ℝ}

variable (n t ε) in
structure Dial (gap μ : ℝ) : Prop where
  time : 0 < t
  pos : 0 < ε
  rate : 0 < μ
  room : gap ≤ μ⁻¹
  ready {w j d g} : q.Ask n t w j d g →
    ∃ c ≤ μ⁻¹,
      (a.sticker P n j d).Regular a.scene.duo.ball c ∧
      Sticker.Regular g a.scene.duo.ball c ∧
      (Dome.lamp (a.season n) w).Shot (q.booth n) (a.sticker P n j d) g t ε μ μ

lemma dial [RadialRoofs] (b : a.Beacon P n)
    (pt : 0 < t) (pe : 0 < ε) (gap) : ∃ μ, q.Dial n t ε gap μ := by
  obtain ⟨c,reg⟩ := regular b
  obtain ⟨_,_,p,e⟩ := b.fires
  obtain ⟨_,x,_,y,shot⟩ := Dome.shots p e q.smul pt pe
  obtain ⟨μ,r,le,hc,hg⟩ := dial_margin (lt_min x y) c gap
  obtain ⟨lx,ly⟩ := le_min_iff.mp le
  exact ⟨μ,pt,pe,r,hg,fun ask =>
    ⟨c,hc,(reg ask).1,(reg ask).2,(shot ask.ready).reduce pt.le lx ly⟩⟩

variable [SteadyRoofs] [BrowseRoofs]
  {q} (o : a.Office r A v H M) {j : ℝ} {d : P.Fees} {g : a.Label hΩ}

lemma Dial.tuned {μ} (tune : q.Dial n t ε M.gap μ)
    (ask : q.Ask n t o.weights j d g) :
    (o.wharf Ω k).Tuned (q.port n k) (a.post P n j d) g.atD t ε μ := by
  have eq := o.slots
  subst Z
  obtain ⟨c,hc,hf,hg,shot⟩ := tune.ready ask
  exact (o.fluent (k := k) n).tuned _ _ _ _ c tune.time M o.active
    (Dome.lamp_steady (a.season n) o.weights c) hf hg ask.trap q.ball tune.pos tune.rate hc tune.room shot

lemma Ask.toll [RadialRoofs] (pt : 0 < t) (ask : q.Ask n t o.weights j d g) :
    (o.wharf Ω k).TollLaw (q.port n k) (a.post P n j d) g.atD t := by
  intro ε pe
  obtain ⟨μ,tune⟩ := q.dial ask.bright.toBeacon pt pe M.gap
  exact ⟨μ,tune.rate,tune.tuned o ask⟩

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
