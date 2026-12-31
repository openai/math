module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Yearbook.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Charging cash

Use the local coverage lemma together with the vacancy estimate.
Consequences in `Bid`: `Available`, `Holes`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Filter Supply PIT Bursary
open scoped Ac _root_.Topology

namespace Yearbook
open Pad

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop} {I : Type}

variable (y : Yearbook s I)

/-- Local input: coverage along an ordinary increment. -/
def Law : Prop :=
  ∀ i A D H, y.t.PaymentLaw s (y.v i) (y.r i) A D H

variable (A D : I → Tokens)

abbrev charge (P : Plate y.p) (X : y.Scores) (i : I) :=
  y.t.debt s (y.v i) (y.r i) (A i) (P.cut i (A i)) (X i _)

set_option backward.isDefEq.respectTransparency.types false in
lemma debt_eq (P : Plate y.p) (X : y.Scores) (i : I) :
    y.debt A P X i = y.charge A P X i := by
  let p := y.t.port (y.v i)
  let s' := (((y.t.a.eye (y.v i)).eval.map ((y.t.actor s).bill (y.r i) (A i))).pull
    (P.cut i (A i)))
  let t : Sb _ := (y.t.special (y.v i)).sp (g.dye (y.word A i) (X i _))
  change rdist s' t = rdist (p.tag s') (p.tag t)
  simp only [rdist, p.gap_tag, show p.W = 1 from y.t.a.w _, div_one]

abbrev chip (i : I) : Spigot (y.M.V i (D i)) :=
  y.t.chipTap s (y.r i) (D i)

abbrev pays (i : I) :=
  y.t.Pays s (y.v i) (y.r i) (A i) (D i) (plus A D i)

abbrev error (P Q : Plate y.p) (i : I) :=
  y.t.chipError s (y.v i) (y.r i) (A i) (D i) (plus A D i)
    (Q.cut i (A i)) (P.cut i (plus A D i))

variable {y A D} {P Q : Plate y.p} {x : Qty} {U : UFrame I} {f : Face} {n : I → Marker}
    (ha : y.Access U f) (fr : Frame (y.station U f) x A D n)

include ha in
lemma Access.balanced (i) : (y.p i).Balanced where
  toFull := ha.aboard.full i
  dark _ := rfl
  scale := y.t.a.scale _
  factor := rfl
  unit := y.t.a.lamp_unit _

include ha fr in
lemma Access.live : ∀ᶠ i in U.f, Live (y.M.bench i) (y.chip D i).val := by
  filter_upwards [ha.quotes, fr.tender.allowed.valid, fr.paid] with i q sub paid
  obtain ⟨_,hs⟩ := (q.bill sub paid.1).1.split
  exact Bid.live ((ha.ready.on.rotor _).map _ ha.staffed.rank) hs

include ha fr in
lemma Access.pay (law : y.Law) : ∀ᶠ i in U.f, y.pays A D i := by
  filter_upwards [ha.sound, ha.quotes, fr.fits.disj, fr.plain, fr.paid,
    fr.strict.plain, fr.strict.allowed.valid] with i sound q d a paid t sub
  exact law i _ _ _ ha.ready q sound ha.staffed ⟨d,rfl⟩ a paid.1 t sub

variable [OpenWater]

include ha fr in
lemma Access.floats : Floats y.p A (y.chip D) (y.station U f) n :=
  Bid.floats (Eventually.of_forall ha.balanced) ha.aboard fr.toGentle fr.tender fr.fits
    (ha.live fr)

include ha fr in
lemma Access.error (ren : Renewal (y.station U f) x P Q) :
    Thin (y.station U f) n (y.error A D P Q) :=
  (ha.floats fr).error (fun i => Q.cut i (A i)) (fun i => P.cut i (plus A D i)) fun c hc =>
    ren.bump c fr.toGentle fr.tender fr.fits hc fr.strict

lemma Law.holes (law : y.Law) : y.Holes := by
  intro A D U f x n ha fr
  exact (ha.floats fr).hole.mono ((ha.pay fr law).mono fun i hi =>
    ⟨gap_nonneg .., hi.hole⟩)

include ha fr in
lemma Access.tally (law : y.Law) (ren : Renewal (y.station U f) x P Q)
    (Z : y.Scores) (hz : Thin (y.station U f) n (y.debt (plus A D) P Z)) :
    Thin (y.station U f) n (y.tally A D Q Z) := by
  have w := ha.floats fr
  refine (((hz.add w.hole).add w.ker).add (ha.error fr ren)).mono ?_
  filter_upwards [ha.pay fr law] with i hi
  refine ⟨rdist_nonneg .., ?_⟩
  rw [y.debt_eq]
  exact hi.rate (Q.cut i _) (P.cut i _) (Z i _)

lemma Law.available (law : y.Law) : y.Available := by
  intro A D P Q U f x n ha fr ren
  have h := ha.pay fr law
  constructor
  · obtain ⟨_,hi⟩ := h.exists
    exact hi.stable
  · exact law.holes ha fr
  · exact ha.tally fr law ren
  · intro X Z hz hx
    change Thin (y.station U f) n (y.debt A Q X)
    change Thin (y.station U f) n (fun i => rdist (y.padAt A D X i) (y.cashAt A D Z i)) at hx
    refine ((ha.tally fr law ren Z hz).add hx).mono ?_
    filter_upwards [h] with i hi
    rw [y.debt_eq]
    exact ⟨rdist_nonneg .., hi.return_rate (Q.cut i _) (Z i _) (X i _)⟩

end Yearbook
end OAI.NumberTheory.Langlands.LatticeModifications.Bid
