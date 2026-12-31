module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Famous
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reveal
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-!
# Speaker restitution

Loss at a tariff equals literal loss on a calibrated, famous speaker;
including a delayed burst.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter PIT Supply Custodian LongBridge
open scoped Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
variable {U : UFrame I} {h : Holders L} {S : Type*}
  {d : Clerk.Desk U h S} {x : Clerk.Client M}
  {X : Cord (desk U h d.W)} {w : Bobbin X x.A}


structure Heard (d : Clerk.Desk U h S) (x : Clerk.Client M)
    {X : Cord (desk U h d.W)} (w : Bobbin X x.A) : Prop where
  ready : Instruments U h d.W
  mounted : w.Mounted d.Z d.ep
  famous : ∃ c, d.Famous x c
  volume : ∀ᶠ i in U.f, (M.bench i).rank (x.E i) = d.W / X.unit i

namespace Heard

local notation "pay" => Tariff.pay (Bobbin.arm w d.Z d.ep id)

private abbrev audible (x : Clerk.Client M) {W} {X : Cord (desk U h W)}
    (w : Bobbin X x.A) (A : X.Cut) (i : I) :=
  (h i).showCut ((h i).c.wr (w.unwind A i) (x.E i))

variable (k : Heard d x w)
include k

private lemma hears (a : S → ℝ) :
    ∀ᶠ i in U.f, audible x w (pay a) i = d.wordCut x a i := by
  filter_upwards [k.ready.live, k.mounted.iso.unwind_pay id a] with i l r
  unfold audible
  rw [r, l.wr _ (l.sal _)]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma audible_sup (A B : X.Cut) :
    ∀ᶠ i in U.f, audible x w (A ⊔ B) i = audible x w A i ⊔ audible x w B i := by
  filter_upwards [k.ready.live] with i l
  unfold audible Bobbin.unwind
  rw [Pi.sup_apply, Palet.map_sup, Palet.wr_sup, l.sup (l.sal _) (l.sal _)]

private lemma broadcasts (A B : X.Cut) :
    X.loss A B = Bud.lot U
      (fun i => worth (Clerk.Desk.hall U L) i (audible x w A i) (audible x w B i)) := by
  apply Bud.lot_congr
  filter_upwards [k.ready.live,k.volume,k.mounted.iso.unwind_gap A B]
    with i l u g
  change gap _ _ / (((h i).width / d.W) * _) = (L i).factor * _ / 1
  unfold audible
  rw [div_one,l.cost, Palet.gap_wr,g,l.rank,u,scale_price]
  ring

variable [Serre.Available.{0}]
variable {a b c : S → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma pair (ha : SmallFee a) (hb : SmallFee b) (hc : SmallFee c) :
    X.loss (pay a) (pay b ⊔ pay c) =
      Bud.bill U (gap (d.ballad x a) (d.ballad x b ⊔ d.ballad x c)) := by
  obtain ⟨_,f⟩ := k.famous
  have st : d.dial.Visible (fun i => d.wordCut x b i ⊔ d.wordCut x c i) := by
    obtain ⟨t,ht,p⟩ := f.visible hb
    exact ⟨t,ht,p.mono fun _ r => le_sup_of_le_left r⟩
  unfold Clerk.Desk.ballad
  rw [← f.flat.photo_sup (f.visible hb) (f.visible hc), k.broadcasts, Bud.lot_eq_bill]
  refine (f.flat.photo_gap (f.visible ha) st).congr' ?_
  filter_upwards [k.hears a,k.hears b,k.hears c,k.audible_sup (pay b) (pay c)]
    with i a b c p
  rw [p,a,b,c]

lemma loss (ha : SmallFee a) (hb : SmallFee b) :
    X.loss (pay a) (pay b) = Bud.bill U (gap (d.ballad x a) (d.ballad x b)) := by
  simpa only [sup_idem] using k.pair ha hb hb

set_option backward.isDefEq.respectTransparency.types false in
lemma burst (ha : SmallFee a) (hb : SmallFee b) (hc : SmallFee c)
    {z : ℝ} (hz : 0 ≤ z) :
    X.loss (pay a) (pay b ⊔ X.delay z (pay c)) =
      Bud.bill U (gap (d.ballad x a) (d.ballad x b ⊔ (d.ballad x c).move (-z))) := by
  obtain ⟨_,f⟩ := k.famous
  rw [← f.ballad_push hc hz, ← k.pair ha hb (hc.add ⟨fun _ => hz,z,hz,fun _ => le_rfl⟩)]
  have j := Cord.Thrifty.of_pos k.ready.ready k.mounted.pos
  exact (j.congr (j.refl _) (j.sup_close (j.refl _)
    ((k.mounted.good id).add (.of_smallFee hc) _ hz))).symm

end Heard
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
