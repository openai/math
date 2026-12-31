module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reign
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Expandable.Ratification
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Engine

/-!
# Era charge activation

Given:

* an Era room: gated, with boilers;
* expandable fares;
* trident activation (`Upgrade`);
* almanac master.

We obtain era funding and actual recipe usage.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Running.positive (r : Running U W) : ∀ᶠ i in U.f, 0 < W i :=
  r.mono fun _ h => zero_lt_one.trans_le h

section
variable (gate : Gate D R g) (room : EngineRoom D R g)
include gate room

lemma Gate.stairs : Stairs D R g := by
  intro I U x lic k k' ord ord' e W r
  have a := room lic r
  obtain ⟨_,hot⟩ := a.hot
  exact hot.level gate.hw ((gate.opens lic).festival r) a.freight ord ord' e

lemma Gate.reign_of_expand
    (up : Upgrade D R g) (master : Master o l)
    (expand : ∀ {I : Type} {U : UFrame I} {x : Slab o l a U} {k},
      x.Licensed D R.ask g → x.Orders g k → Expandable U (x.book o g k)) :
    Reign D R g := by
  have crown : ∀ {I : Type} {U : UFrame I} {x : Slab o l a U} {k},
      x.Licensed D R.ask g → x.Orders g k →
        (x.book o g k).Crown U g.n (g.price x.t k.fare) := by
    intro I U x k lic ord
    have ci := (((gate.opens lic).festival (W := fun _ => 1)
      (.of_forall fun _ => le_rfl)).crew (.inl rfl)).runs.ci

    exact master.crown (gate.pavilion.credentials lic ord)
      (Expandable.invests (expand lic ord) (up (gate.stairs room) lic ord))
  exact ⟨gate,room,crown,fun lic ord r => Expandable.quorum (expand lic ord) r.positive
    ((crown lic ord).redeemed.invests.deploys r.positive)⟩
end

section Shift
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
  {q : Nat.Primes} {l : S.Scope q} {b : Banner l a}
  {v : I → Venue l (fun _ => a)}
  {u : b.Invoice v → Sb X} {t : b.Invoice v → Sb Y}

omit [GenericKit] [VelocityKit] [Serre.Available]

lemma sweep_push (f : Mor X Y) (h : ∀ d : b.Invoice v, d.Valid U → f.push (u d) ≤ t d)
    (Ω : Plaque S) :
    f.push (sweep U u Ω) ≤ sweep U t Ω :=
  le_iInf₂ fun d g => (f.push_mono (sweep_le g)).trans (h d g.toValid)

lemma sweep_iso (i : IsoA X Y)
    (h : ∀ d : b.Invoice v, d.Valid U → i.hom.push (u d) = t d) (Ω : Plaque S) :
    i.hom.push (sweep U u Ω) = sweep U t Ω := by
  refine le_antisymm (sweep_push _ (fun d v => (h d v).le) Ω) ?_
  rw [i.push_eq_pull,← Mor.push_le_iff]
  exact sweep_push _ (fun d v => Mor.push_le_iff.mpr (by rw [← i.push_eq_pull,h d v])) Ω

end Shift

attribute [local instance] meal_complete

variable [U.CI] {w : Boilers R x g W}

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)


lemma Boilers.Steam.shifts (hot : w.Steam (fun d => d.Valid U)) :
    Async (K).st g.pair w.recipe g.High := by
  intro q b b' y m c y' m' c' i high ha hb path
  exact sweep_iso i (hot.dispatch high ha hb path)

namespace Reign

variable (h : Reign D R g) (lic : x.Licensed D R.ask g) (r : Running U W)
  (hot : w.Steam (fun d => d.Valid U))
include h lic r

omit [U.CI] in
lemma deploys {k} (ord : x.Orders g k) :
    (x.book o g k).Deploys U (g.price x.t k.fare) W :=
  (h.crown lic ord).redeemed.invests.deploys r.positive

include hot

lemma shows : (K).Shows x.T g.b (R.movies x g W) g.High (g.price x.t) w.draft := by
  intro t high v
  have ord : x.Orders g t.toSticker := ⟨v.focal,high⟩
  obtain ⟨c,bill⟩ := (((h.gate.opens lic).festival r).crew (.inl rfl)).runs.fee t v
  exact ⟨c,(hot.radar high v bill).plays (h.deploys lic r ord)
    (h.quorum lic ord r) ((h.crown lic ord).width W ⟨_,zero_lt_one,r⟩)⟩

lemma bylaw : w.Bylaw := by
  have fest := (h.gate.opens lic).festival r
  have crew := fest.crew (.inl rfl)
  have show1 := h.shows lic r hot
  have floors {k b y m c} (ord : x.Orders g k) (ha : Swell M (K).st k.fare b y m c) :
      Counter U (x.book o g k) W c (w.wrap.k k.fare b) :=
    hot.counter h.gate.hw fest (h.engine lic r).freight ord (h.deploys lic r ord) ha
  refine ⟨hot,floors,hot.shifts,show1,?_,fun z =>
    ⟨crew.runs,show1,z, fun use => (h.crown lic use.symm).redeemed⟩⟩
  intro z
  refine ⟨?_,?_⟩
  · intro q b y m c high ha
    obtain ⟨k,rfl,focus⟩ := crew.supply ha.white
    have ord : x.Orders g k := ⟨focus,high⟩
    exact (floors ord ha).revenue (h.deploys lic r ord) (h.quorum lic ord r)
      ((h.crown lic ord).redeemed.long W z)
  · intro q b y m c q' b' y' m' c' high ha high' hb e ey f
    exact sweep_push _ (hot.sends high ha high' hb e ey f)

omit hot in
lemma play : ∃ v : Boilers R x g W, v.Bylaw := by
  obtain ⟨_,steam⟩ := (h.engine lic r).hot
  exact ⟨_,h.bylaw lic r steam⟩

end Reign

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
