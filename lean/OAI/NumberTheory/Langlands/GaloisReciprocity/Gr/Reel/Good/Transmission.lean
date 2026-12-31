module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Trim

/-!
# Finishing the transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

namespace Reel.Good

variable {V : ∀ i, View (A i)} {S : Source V} {R : Reel r S}

private theorem match_sp (w x p a b) :
    R.wet w p a b (fun i => (V i).sp w p a b (x i)) =
      fun i => sp _ p a b (R.dry w x i) :=
  funext fun i => ((R.e i).sp_dry w (x i) p a b).symm

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]
  (h : R.Good)

include h

private theorem ceiling {w x u} (hx : Ceiling U V w x u) :
    (R.scene.rail w).Ceiling U (R.dry w x) u := by
  intro v hv
  filter_upwards [h.warp, hx v hv] with i hi he
  rw [EReal.coe_neg]
  exact (EReal.neg_le_neg_iff.mpr he).trans (hi.fee w (x i))

variable [∀ i p, ((A i).prime p).canSpec.Good] [GoodModelAPI]

theorem transmission {t : R.scene.Trim} (ht : R.scene.Polished t)
    (hs : Slides r) (rain : ClearRain r)
    (wt : ∀ i p, ((A i).prime p).weight = 1)
    (slots : R.scene.Slots) :
    Transmission U S (R.target t) where
  toArrowLaws := h.arrows hs ht
  balanced := h.balanced
  tape := ht.laws
  mult := rfl
  dryGrade _ {w} hw :=
    (R.scene.rack w).dry_grade _ _ (h.ready hw) (fun i => (V i).cpos.le)
      (fun i => (R.e i).dry w) (h.warp.mono fun _ hi => ⟨hi.dry w, fun _ => rfl⟩)

  wetGrade _ _ {w} hw p a b := by
    let c i := (Stack.mk (S.stair w i)).mist ((A i).prime p).canSpec a b
    obtain ⟨G, hG, hc⟩ := (R.scene.rack w).wet_grade c (fun i => (V i).c) (h.ready hw)
      (fun i => (V i).cpos.le) p a b (fun i => (R.e i).wet w p a b)
      (h.warp.mono fun i hi => ⟨hi.wet .., fun j => ((R.e i).sp_dry ..).symm⟩)
    refine ⟨G, hG, fun i j => ?_⟩
    rw [hc]; rfl
  visible {w _ _} hw hx := (R.scene.rack w).visible (h.ready hw) (h.ceiling hx)
  fee {w x z _} hw hz hx :=
    Rack.Read.fee (m := R.scene.rack w) (x := R.dry w x) (z := z)
      (h.ready hw) hz (h.ceiling hx)
  sweep {w x z u} hw hz hx p a b := by
    change rdist (sp (R.scene.rack w).Z p a b z)
      ((R.scene.rack w).wet p a b (R.wet w p a b _)) ≤ 2 * u
    rw [match_sp]
    exact Rack.Read.sweep (h.ready hw) rain hz (h.ceiling hx) p a b
  dryBox {w} hw D := by
    change (R.scene.rack w).Read (R.dry w _) (t.tape.evG D w).range
    rw [← ht.box hw]
    exact (slots.read hw D).congr (h.ready hw) (h.warp.mono fun _ hi => (hi.box hw D).symm)

  wetBox {w} hw p a b D := by
    change (R.scene.rack w).wet p a b (R.wet w p a b _) =
      sp (R.scene.rack w).Z p a b (t.tape.evG D w).range
    rw [match_sp, ← ht.box hw, ← (slots.read hw D).flat rain (h.ready hw) (fun i => wt i p)
      (slots.level hw D) (slots.ceiling hw D) (slots.flat hw D p a b)]
    rw [Rack.wet_eq _ (h.ready hw).active, Rack.wet_eq _ (h.ready hw).active]
    apply PlaceBridge.win_congr
    filter_upwards [h.warp] with i hi
    exact congrArg
      (fun x => ((R.scene.rail w).s i).wet _ a b (sp _ p a b x))
      (hi.box hw D)
  dryFlat {w} D hD := by
    have hw := (D.mass_pos.trans hD).le
    refine (slots.level hw D).congr' ?_
    filter_upwards [slots.rank D hD, h.warp] with i eq hi
    unfold Rail.bill bill
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq]
    change rk ((R.e i).s.box w D ⊓ (R.e i).dry w (S.stair w i j)) - _ = _
    rw [← hi.box hw, ← (hi.dry w).inf, (hi.dry w).rank]
    rfl
  wetFlat {w} D hD p a b := by
    have hw := (D.mass_pos.trans hD).le
    refine Tendsto.congr' ?_ (slots.flat hw D p a b)
    filter_upwards [slots.rank D hD, h.warp] with i eq hi
    unfold Stack.surge bill
    refine Finset.sum_congr rfl fun j _ => ?_
    let σ := ((A i).prime p).canSpec

    rw [sp, σ.rk_sp, eq, wt, one_mul]
    change rk (sp _ p a b ((R.e i).s.box w D) ⊓
      sp _ p a b ((R.e i).dry w (S.stair w i j))) - _ = _
    rw [← hi.box hw, Warp.sp_dry, Warp.sp_dry, ← (hi.wet ..).inf, (hi.wet ..).rank]
    rfl

end Reel.Good

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
