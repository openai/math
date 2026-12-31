module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpCuts
import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.ExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Purse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Ship
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Delivery of affordable samples

Complete the exact-response delivery stage of the forward argument,
assuming the depth and slot-richness theorems for emitter tapes.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

private lemma pay {x y : EReal} {c d : ℝ} (hy : -y ≤ c) (h : y ≤ x + d) :
    -x ≤ ↑(c+d) := by
  have l := (EReal.neg_le.mp hy).trans h
  rw [EReal.neg_le, ← EReal.coe_neg, neg_add, EReal.coe_add, EReal.coe_neg]
  apply (add_le_add l le_rfl).trans
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

variable [ETape.DepthAPI]

private lemma liftRate (h : t.Valid) : LiftRate t := by
  intro p B u w hb hu X hx c hc
  obtain ⟨Y,rfl⟩ : ∃ Y, (t.evG B w).push Y = X :=
    ⟨_, (Mor.push_pull _ _).trans (inf_eq_left.mpr hx)⟩
  let Z := (t.radSG p B u w).push Y
  have comm : t.evG B w ≫ₐ t.radTG p u w = t.radSG p B u w ≫ₐ t.evG B u := by
    rw [ETape.evG, ETape.radTG, ETape.radSG, ETape.evG, Arith.Bundle.map_seq_map,
      Arith.Bundle.map_seq_map, h.ev_radT p B (B.mass_pos.trans hb).le hu]
  rw [← Mor.seq_push, comm, Mor.seq_push, Paid, d_ev h hb] at hc
  rw [Paid, d_ev h (hb.trans_le hu), rk_ev h (hb.trans_le hu)]
  apply pay (y := (t.S B u).d Z) hc
  have hg := (h.sharp p B hu).generic
  have hi : (t.radSG p B u w).IsIso :=
    (t.S B w).iso.inv_isIso.seq (hg.seq (t.S B u).iso.hom_isIso)
  have hd : 0 ≤ B.upperDepth p (w-u) :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr hu) (mul_pos B.pos (logPrime_pos _)).le)
      B.band.upper_pos.le
  have e : ((t.S B w).map (t.S B u) (t.radS p B u w)).pull Z = Y :=
    hi.monic.pull_push _
  have d := (h.depthLaws.capture p B hu).d_le hg e hd
  rw [h.places.weight (mem_univ p), one_mul, mul_comm] at d
  exact d

omit [ETape.DepthAPI] in
private lemma purse {K : Packet} {k : Kit t} (h : On K k)
    (hp : p ∈ K.sig.good) (i c s) :
    Purse t p w ((k.piece i c s).dry w) := by
  apply (h.approved i c s).bill.purse hp
  · intro B hb
    exact le_sup_left.trans_eq (h.dry_complement hb i c s).2
  · intro B u hb hu
    exact h.project p hb hu i c s

public theorem deliveryAPI [ETape.SlotRichAPI] : DeliveryAPI where
  deliver ht hm K hK k hk := by
    have h : On K k := ⟨ht,hm,hK,hk⟩
    obtain ⟨p,hp⟩ := Filter.nonempty_of_mem hK.cofin
    obtain ⟨q,hq⟩ := rapid ht.pos ht.short
    exact h.ship q hq.toValid fun hw =>
      ⟨_, hq.affordable ht hm (liftRate ht) p hw, purse h hp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

