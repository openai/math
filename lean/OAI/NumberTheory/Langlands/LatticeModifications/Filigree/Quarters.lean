module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin

/-!
# Lounge venue

Court credentials to be used with the buyers' KH ABI.

Given a Scope **Bazaar** for a reservoir r and census c:

* At a stocked Lounge, all district clearances are sound.
* Accepted crowns all furnish activation venues.
* Portrait and may use polar diadem.

One can pair this with an **Oriel** at some eligible outpost to buy
Fief and Ahead. No assumption on *how* clearance is purchased
(e.g. via absolute CM mint).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open KH Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Lounge

variable {g : Rise l Unit} (L : Lounge g) {D : Diadem g}

def rent (t : S.FanMap) (x : S.clock.Pigment → ℝ) (y : ℝ) :=
  t.mass * L.weave.form.vol (g.cloth x,y)

abbrev district (d : Daylight S) (Y : Set (Root g)) (t : S.FanMap) :=
  L.zone d Y t t.mass

abbrev gallery (k : Crown D) (t : S.FanMap) (c : L.Seal) :=
  L.room k c (t.coin l)

def site (k : Crown D) (t : S.FanMap) (c : L.Seal) (n : ℕ+) :
    Site k.province where
  D := n.val * D.A.depth
  e := k.coupon L.weave c n (t.coin l)
  R := L.rent t

lemma site_eq (d : Daylight S) (Y : Set (Root g)) (k : Crown D) t c n :
    L.site k t c n = (L.district d Y t).site (L.gallery k t c) n := rfl

end Lounge

structure Bazaar (l : S.Scope p) (r : Reservoir) (c : Census) : Prop where
  basic : c.Basic
  portrait : (l.setting Unit).Portrait
  sound {g : Rise l Unit} {L : Lounge g} {Y} :
    L.Stocked r Y → ∀ d t,
      (L.district d Y t).Sound d (c.emblem l)
  shows {g : Rise l Unit} {L : Lounge g} {Y} {D : Diadem g}
    {k : Crown D} {t σ} :
    L.Stocked r Y → Cutglass D → c.accept k → L.Aligned t σ →
      ∀ d, (L.district d Y t).Shows (c.emblem l) (L.gallery k t σ)

variable {r : Reservoir} {c : Census}
  {g : Rise l Unit} {L : Lounge g} {Y : Set (Root g)}

lemma Bazaar.cutglass (h : Bazaar l r c) (g : Rise l Unit) (n) :
    Cutglass (polar g n) := cutglass_polar h.portrait _

lemma Bazaar.exists_crown (h : Bazaar l r c) (ho : g.Ordinary) :
    ∃ D : Diadem g, Cutglass D ∧ ∃ k : Crown D, c.accept k := by
  obtain ⟨n,_,k,ok⟩ := crown_polar h.basic ho 0
  exact ⟨_,h.cutglass _ n,k,ok⟩

open Supply

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {L : Lounge g} {Y : Set (Root g)}

lemma Bazaar.vested
    {day : Daylight S} {D : Diadem g} {k : Crown D} {t}
    {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y}
    {F' f j K} {v : I → Ribbon o S} {σ a}
    (h : Bazaar l r c) (e : Oriel o day (c.emblem l))
    (st : L.Stocked r Y) (b : Cutglass D)
    (ok : c.accept k) (align : L.Aligned t σ)
    (cam : Campaign (L.district day Y t) day (c.emblem l) d T F' f j K)
    (pay : (L.district day Y t).Paid d T f j K v)
    (apos : 0 < a) (alt : a < L.rate day Y K)
    (n) :
    Vested day (c.emblem l) d T F' f a (L.site k t σ n) v := by
  obtain ⟨g,p⟩ := e.redeem cam pay (h.shows st b ok align day)
  exact ⟨apos,j,_,g,alt,p n⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
