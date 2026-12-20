module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Pulley
public import OAI.NumberTheory.RankCircuits.Crystal.Percussion
public import OAI.NumberTheory.RankCircuits.Rocket.Remote

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Printer]

variable {a b : Duet}

/-- Two-row burn at the given clocks. -/
@[internal] def flare (a : Duet) (c : Clocks) (m : ℝˢ) : Hearth.Tag :=
  .burn (.pair (duetRow a 0) (ifst c) (duetRow a 1) (isnd c)) m

/-- Duo unused in permit. -/
@[internal] def FreshPair (p : Permit) (a : Duet) :=
  ∀ i, duetRow a i ∉ p.rows

/-- Deck step in the pool. Shared among shapes with this Foot. -/
def ratchet (l : Low s) (h : Adjacent a b) (f : Foot) (x : (z.Pool s).Pt) :=
  z.pulley s h f x + z.onto l (z.ray (pilot z.E)) + z.onto l (z.ray (reed z.E h))
    + z.onto l (z.back (jacket z.E))

/-- Candidate step unsheared. -/
def climb (l : Low s) (h : Adjacent a b) (f : Foot) (u v : ℝˢ) (x : (z.Pool s).Pt) :=
  (z.thrust s b (dst f) v)⁻¹ (z.ratchet l h f (z.thrust s a (src f) u x))

def rebate (E : EC.Env) : ℝˢ := Igneous.W * hlog ((stepN E:ℝˢ)^12)

structure Ascent : Prop where
  gap {s : Slot} (l : Low s) {a b : Duet} (h : Adjacent a b)
      {f : Foot} {c : Clocks} {u : ℝˢ} {d : Clocks} {v : ℝˢ} (fit : Fits f c u d v) (small : |u| ≤ expU 4095)
      (small' : |v| ≤ expU 4095) {m : ℝˢ} {p p' : Permit} {w : Weights} {X : Pin → z.Z.Pt} {x y : z.Z.Pt}
      (fresh : FreshPair p b)
      (hx : z.Fired p (flare a c m) x)
      (hy : z.Charged p' (flare b d m) w X y) :
    let Z := z.climb l h f u v (z.onto l x)
    let I i := z.onto l (X i)
    let Y := z.onto l y
    gS.res (z.harp.cost (flare b d m) y).val + fid w I Y + Y.d Z ^ 2/2 ≤
      gS.res (z.harp.cost (flare a c m) x).val + fid w I Z
  save {s : Slot} (l : Low s) {a b : Duet} (h : Adjacent a b) (f : Foot) (u v : ℝˢ)
      {p p' : Permit} {c : Clocks} {m : ℝˢ} {start x : z.Z.Pt}
      (hs : z.Node p start) (fa : FreshPair p a) (fb : FreshPair p b)
      (hx : z.Fired p' (flare a c m) x) :
    let X := z.onto l x
    let S := z.onto l start
    ((z.climb l h f u v X).d S).val ^ 2 + rebate z.E ≤ₐ[Q 399] (X.d S).val ^ 2

variable (l : Low s) (h : Adjacent a b) (f : Foot)

omit [z.Ukulele] in
lemma ratchet_d (x y) :
    (z.ratchet l h f x).d (z.ratchet l h f y) ≤ x.d y := by
  unfold ratchet
  refine (Pt.d_add_right ..).trans ((Pt.d_add_right ..).trans ((Pt.d_add_right ..).trans ?_))
  exact ((z.pulley s h f).d x y).le

omit [z.Ukulele] in
lemma d_climb (u v x y) :
    (z.climb l h f u v x).d (z.climb l h f u v y) ≤ x.d y := by
  rw [climb,climb,Arena.Obj.Iso.d]
  exact (z.ratchet_d l h f _ _).trans ((z.thrust ..).d x y).le

variable [z.Airtime]

@[legal] lemma legal_ratchet : Legal (fun s (l : Low s) a b (h : Adjacent a b) =>
    z.ratchet l h) := by
  change Legal (fun s (l : Low s) a b (h : Adjacent a b) f x =>
    z.pulley s h f x + z.ontoFit l _ (z.exposed_ray l (pilot z.E)).fits
      + z.ontoFit l _ (z.exposed_ray l (reed z.E h)).fits
      + z.ontoFit l _ (z.exposed_back l (jacket z.E)).fits)
  legal

@[legal] lemma legal_climb : Legal (fun s (l : Low s) a b (h : Adjacent a b) =>
    z.climb l h) := by unfold climb; legal

omit [z.Printer] [z.Airtime] in
lemma Exposed.onto_perm {z : Archive} [z.Ukulele] {l : Low s} {x : z.Z.Pt} (p : z.Exposed l x)
    (σ : HPerm (Actor z.E)) :
    z.onto l (z.permActor σ x) = z.poolPerm s σ (z.onto l x) :=
  p.onto_drive (varnish_pm ..)

omit [z.Printer] [z.Airtime] in
lemma Exposed.perm_fixed {z : Archive} [z.Ukulele] {l : Low s} {x : z.Z.Pt}
    (p : z.Exposed l x) {σ : HPerm (Actor z.E)}
    (g : (z.permActor σ x).Near Leaf.pressS x) :
    z.poolPerm s σ (z.onto l x) = z.onto l x := by
  have q : z.Exposed l (z.permActor σ x) := p.drive (varnish_pm ..)
  rw [← p.onto_perm,q.eq_iff p]
  trop

variable [z.Weld]

lemma ratchet_motion (m : Move) (x) :
    z.ratchet l h f (z.poolMotion s m x) = z.poolMotion s m (z.ratchet l h f x) := by
  have commute : z.pulley s h f (z.poolMotion s m x) = z.poolMotion s m (z.pulley s h f x) :=
    congrArg (fun g : (z.Pool s).Aut => g x) (z.pulley_motion l h f m).eq
  rw [ratchet,ratchet,Arena.Obj.Iso.map_add,Arena.Obj.Iso.map_add,Arena.Obj.Iso.map_add,commute]
  unfold poolMotion
  rw [(z.exposed_ray l _).perm_fixed
        (z.permActor_ray (move_pilot _ m) (by brief) (by brief)),
      (z.exposed_ray l _).perm_fixed
        (z.permActor_ray (move_reed _ h m) (by brief) (by brief)),
      (z.exposed_back l _).perm_fixed
        (z.permActor_back (move_jacket _ m) (by brief) (by brief))]

omit [z.Weld] in
lemma gap_on_idle (x : z.Z.Pt) {p w X y} (hy : z.Charged p .idle w X y) (Z) :
    let I i := z.onto l (X i)
    let Y := z.onto l y
    gS.res (z.harp.cost .idle y).val + fid w I Y + Y.d Z ^ 2/2 ≤
      gS.res (z.harp.cost .idle x).val + fid w I Z :=
  (hy.report l).gap Z (fun _ _ => by rw [Tag.score_idle,Instrument.band_zero]; simp)

end OAI.NumberTheory.RankCircuits.Archive
