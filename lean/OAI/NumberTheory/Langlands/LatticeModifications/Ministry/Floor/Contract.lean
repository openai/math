module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Holding.Bounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Guided
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded

/-!
# Mixed contracts

The pairing settlement criterion applies: charge jointly on the
marked page, and on the unary union partner at the unary toll.
Conclusion is a fee sum inequality with window decorations
merged (one window, including when both are decorated).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}


namespace Floor

def wingLabel (Q : Floor v.wheel h e) (a : e.P.O.Fee) : Bool → e.P.O.Fee
  | false => a
  | true => Pillar.addC a Q.W

namespace Guided
variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable {x : Pod B M} {i : v.Ramp x} {π : e.P.O.Prices x.P} {d : Bool} {c : Caller x L}
variable (g : Q.Guided paint f θ k u i π d c)
variable {w : Qty} {b : x.P.Yaw}

include g

lemma cut (b j) :
    c.fee.cut b j = (Q.unary d).annual.plate 0 (Q.wingLabel (yawRate π b) j) := by
  cases j
  · exact g.reins.high b
  · exact g.reins.low b

lemma ticket (l : x.edict.head.live w b) (j) :
    e.P.O.Valid (Q.wingLabel (yawRate π b) j) := by
  have v := (g.wing_live l).valid
  cases j
  · exact v
  · exact v.shift (g.paid.good d).sound (zero_le_one.trans g.operating.scaled.width)

lemma split (a : v.m.Q.Yaw) (b j j') :
    Q.label (rate θ (a + i.map.yaw b)) (j || j') ≤
      Q.label (rate θ a) j + e.via d (Q.wingLabel (yawRate π b) j') := by
  have l : rate θ (a + i.map.yaw b) = rate θ a + e.via d (yawRate π b) := by
    rw [← g.fee]
    unfold rate
    rw [map_add,map_add,map_add]
  rw [l]

  intro z
  cases j <;> cases j'
  · exact le_rfl
  · exact (add_assoc _ _ _).le
  · exact (add_right_comm _ _ _).le
  · exact (add_assoc _ _ _).le.trans (add_le_add
      (le_add_of_nonneg_right (zero_le_one.trans g.operating.scaled.width)) le_rfl)

variable [PrintingKit]

lemma part {Y} (p : v.Part x w Y) :
    ∀ᶠ t in v.U.f, PlainPage (wing v.wheel s d) (Y ∘ Prod.mk t) :=
  p.mono fun _ h => by
    obtain ⟨m,o,-⟩ := h
    exact retunePage (PrintingKit.ord o) g.reins.frame g.reins.kit g.reins.face

omit [PrintingKit] in
lemma settleProduct {P D : PIT.Plate ((Q.envelope f θ).lamp k)}
    {R : PIT.Plate L} {A Y : v.Years → Tokens} {m : v.Years → Marker}
    (paid : ∀ᶠ t in v.U.f,
      let C := A ∘ Prod.mk t
      let B := Y ∘ Prod.mk t
      Settled v.wheel h (m ∘ Prod.mk t)
        (fun i => ((Q.envelope f θ).layer P t).product R i (C i) (B i) (C i ∪ B i))
        (fun i => ((Q.envelope f θ).layer D t).cut i (C i ∪ B i))) :
    Ble v.st ((Q.envelope f θ).lamp k) m
      (fun n => P.product ((Q.envelope f θ).loft k R) n (A n) (Y n) (A n ∪ Y n))
      (fun n => D.cut n (A n ∪ Y n)) := by
  apply g.settle_st (X := fun y => M.V y.2 (A y ∪ Y y))
  exact paid

omit g [PrintingKit] in
lemma layerCut (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q)
    (Q : Floor v.wheel h e) (k : v.Pick) (t) (a : v.Yaw) (j) :
    (Q.envelope f θ).layer (k := k) (((Q.envelope f θ).office k).duo.cut a j) t =
    Q.screen (f.current k a.1.drift (Q.label (rate θ a.2) j) t) := rfl

theorem mixed : Arena.Mixed (Q.envelope f θ) k i c := by
  intro _ a w b z l A m Y o y fits j j'
  rw [g.cut b j']
  have yaw : a + (v.legacy i).yaw b = (a.1,a.2 + i.map.yaw b) :=
    Prod.ext (add_zero _) rfl
  rw [yaw]
  have hj := Holding.aperture z
  have vv := g.paid.eagle
  apply g.settleProduct
  filter_upwards [g.frame.small k vv hj (g.label_valid a.2 j),
    g.frame.small k vv hj (g.label_valid (a.2 + i.map.yaw b) (j || j')),
    g.frame.via k vv hj (g.label_valid a.2 j) (g.ticket l j') d,
    g.paidSlice (Arena.widen_ord o), g.part y,
    Slices.fits (Arena.widen_fits fits)] with t hs ht eq A' B' fit
  rw [layerCut,layerCut]
  have le := (f.monotone k (g.split a.2 b j j') a.1.drift t).trans
    (le_sup_left.trans_eq eq)
  exact g.paid.pairing A' B' fit hs (g.paid.small (g.ticket l j')) ht le

end Guided
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
