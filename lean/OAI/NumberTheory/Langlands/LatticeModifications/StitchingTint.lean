module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StepProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Color

/-!
# Tints and negatives across the curtain

Annual pull through the billing morphism, with the same
tint across positive slots.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

variable [Serre.Available.{0}] {C : Ac.{0}} [Abel C]
  {I : Type} {U : UFrame I} {H : I → Heart}
variable {E : AF C (step U H).C} {X Y : C}
variable {R S : ∀ i, (H i).C} {x : Clasp E X R} {y : Clasp E Y S}

lemma Tints.pull_through {s t} {f : Mor X Y} {g : ∀ i, Mor (R i) (S i)}
    (hs : y.Tints s t) (hf : x.Rel y f g) (he : E.Exact) :
    x.Tints (f.pull s) (fun i => (g i).pull (t i)) := by
  rw [rel_iff] at hf
  rw [Tints, he.sub_pull, (plan U H).sub_pull x.obj y.obj g t, ← hs]
  apply x.iso.hom_epic.pull_injective
  erw [x.iso.hom_monic.pull_push, ← Mor.seq_pull x.iso.hom,
    ← hf, Mor.seq_pull, y.iso.hom_monic.pull_push]

lemma tints_exists (x : Clasp E X R) (s : Sb X) :
    ∃ t, x.Tints s t :=
  let ⟨t,h⟩ := (plan U H).sub_surjective x.obj (x.iso.hom.push (E.sub s))
  ⟨t,h.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {D : Daylight S}

variable {d : Deck U} {m : (P.seat.script.theme I).Records}

open Stamp Stereo Almanac Filter _root_.Topology Anchor

local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m

variable {z : Buoy I W.bg.N.op}

variable {y : P.Suit}
local notation "Q" => P.shadow t y
local notation "n" => Pulp.project (P.pulp t) m
local notation "A'" => Stamp.radio Q n z
local notation "A" => Stamp.radio P m z


variable {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}
local notation "K" => Gig.Seat.series (P.role d m) θ.pair
local notation "L" => Gig.Seat.series (Stay.role Q d n) θ.pair
local notation "Y" =>
  Years.harbor (Seat.years (Stay.seat Q) I) U θ.pair.face n


namespace Curtain

lemma valid_shadow (h : P.Curtain t θ j U d m y s) (hz : z.Valid X) :
    z.Valid Y :=
  Stereo.tray_escapes («K» := K) («L» := L) h.plug rfl (Eventually.of_forall fun _ => rfl) z hz

lemma tint_year (h : P.Curtain t θ j U d m y s)
    (u : (((P.pulp t).jump y U).calendar.harbor θ.pair.face m n).Band)
    (i) (hi : u.atRow i)
    (sub : z.bag i ⊆ ((K).tray i).kit.tokens) (pl : (z.bag i).Plain)
    (x : ((A) i).ray) :
    ∃ q, ((z.strip u).clasp i hi).Tints x q ∧
      (P.pulp t).glare y (((A) i).shot.feed.pull x) = ((A') i).shot.feed.pull (q i) := by
  obtain ⟨q,hq⟩ := ((z.strip u).clasp i hi).tints_exists x
  refine ⟨q,hq,?_⟩
  have baked := eventually_pure.mp (h.jumps.done (I := I) ⟨pure i⟩)
  have e := Follow.expose K L (u.foot i hi) (z.bag i) (z.aux i)
    (baked.printed.ticket (m i) n (u.good i hi)) sub pl
  have w := hq.pull_through e (u.foot i hi).lens.scales.exact
  erw [← ((A) i).expose_self, ← ((A') i).expose_self]
  exact (h.jumps.tints U i (m i) n (u.good i hi) _ _ _).mp w

lemma tint_vote (h : P.Curtain t θ j U d m y s)
    (hz : z.Valid X) (u : (((P.pulp t).jump y U).calendar.harbor θ.pair.face m n).Band) (x : (A).Domain) :
    ∃ x' : (A').Domain, (∀ᶠ i in U.f, (P.pulp t).glare y (neg P m z x i) = neg Q n z x' i) ∧
      Paints h.plug.flash.left (Flash.right (.id U) (Y).H)
        (((z.strip u).place h.plug).total hz.holds)
        (((A).table U).vote x) (((A').table U).vote x') := by
  have aux : ∀ᶠ i in U.f, ∃ b : ((A') i).ray,
      (P.pulp t).glare y (neg P m z x i) = ((A') i).shot.feed.pull b ∧
      ∀ hi, ∃ q, ((z.strip u).clasp i hi).Tints (x i) q ∧ q i = b := by
    filter_upwards [u.large, hz.focal.allowed.valid,hz.focal.plain] with i hi sub pl
    obtain ⟨q,tq,g⟩ := h.tint_year u i hi sub pl (x i)
    exact ⟨_,g,fun _ => ⟨q,tq,rfl⟩⟩
  obtain ⟨x',hx⟩ := U.eventually_exists.mp aux
  have tn : (z.strip u).Tints x x' := by
    filter_upwards [hx] with i hx hi
    obtain ⟨q,tq,e⟩ := hx.2 hi
    exact ⟨_,_,tq,.refl _,heq_of_eq e⟩
  exact ⟨x',hx.mono fun i hi => hi.1,
    (tn.tint h.plug).total hz.holds
      (Table.push ((A).table U) hz.holds _)
      (Table.push ((A').table U) (h.valid_shadow hz).holds _)⟩

end Curtain
end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
