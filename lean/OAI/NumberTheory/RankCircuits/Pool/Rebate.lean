/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Volume
public import OAI.NumberTheory.RankCircuits.SQ.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open Tally Curve

variable {z : Station} {L H : Slot} {p : HPrime}
variable (k : SQ.Setup z)

private theorem sum_refund {S : Slot} {x}
    (pays : ∀ ⦃p⦄, p ∈ z.hits L H → p ∈ k.roof.pays) (U V) :
    let a := k.body S x
    Scale.sum (fun i : z.hitIdx L H => a.refund a (Hom.id _) U V (ival i))
      ≤ a.rebate a (Hom.id _) U V := by
  intro a
  rw [z.sum_hitIdx L H (a.refund a (Hom.id _) U V) (a.legal_refund_p _ _ _ _)]
  exact Scale.sumOn_le_of_subset (s := z.hits L H) (t := k.roof.pays)
    (a.legal_refund_p _ _ _ _) pays
    (fun _ _ _ => a.refund_nonneg ..)

private theorem quote_refund {S : Slot} {x} (l : z.Live S) (hp : z.Has p)
    (coat : k.coat p = .canon)
    {X : z.H.Obj} (q : z.Y S p .canon ⟶ₕ X) (U V) :
    let a := k.body S x
    let r W := q.image (z.paint S p .canon W)
    (r (U ⊔ V)).leak (r U ⊔ r V) ≤ a.refund a (Hom.id _) U V p := by
  intro a
  dsimp only
  rw [← q.image_sup]
  apply (q.leak_image_le ..).trans
  rw [(a.spec_id hp).refund_eq,Hom.id_pass,Hom.id_pass]
  rw [show a.red p = z.paint S p (k.coat p) from
    k.slot_red l hp x (by rw [coat]; exact z.valid_canon)]
  rw [coat]

theorem poolLow_rebate (pays : ∀ ⦃p⦄, p ∈ z.hits L H → p ∈ k.roof.pays)
    (coat : ∀ ⦃p⦄, p ∈ z.hits L H → k.coat p = .canon)
    (x) (U V) :
    let a := k.body L x
    let r := z.poolLow L H
    (r (U ⊔ V)).leak (r U ⊔ r V) ≤ a.rebate a (Hom.id _) U V := by
  dsimp only
  refine le_trans ?_ (sum_refund k pays U V)
  let e W (i : z.hitIdx L H) := z.lensLowAt .lo L H (ival i) W
  have : ∀ W, Legal (e W) := fun W => by unfold e; legal
  change (Sub.pi (e _)).leak (Sub.pi (e U) ⊔ Sub.pi (e V)) ≤ _
  rw [← Sub.pi_sup (U:=e U) (V:=e V),Sub.leak_pi (e _) (fun i => e U i ⊔ e V i)]
  focus_sum
  · intro i
    have hp := z.mem_hits_ival i
    exact quote_refund k (z.hits_low hp) (z.hits_has hp) (coat hp)
      (z.lensLow .lo L H _) U V

theorem poolHigh_rebate (pays : ∀ ⦃p⦄, p ∈ z.hits L H → p ∈ k.roof.pays)
    (coat : ∀ ⦃p⦄, p ∈ z.hits L H → k.coat p = .canon)
    (x) (U V) :
    let a := k.body H x
    let r := z.poolHigh L H
    (r (U ⊔ V)).leak (r U ⊔ r V) ≤ a.rebate a (Hom.id _) U V := by
  dsimp only
  refine le_trans ?_ (sum_refund k pays U V)
  let e W (i : z.hitIdx L H) := z.lensHighAt .lo L H (ival i) W
  have : ∀ W, Legal (e W) := fun W => by unfold e; legal
  change (Sub.pi (e _)).leak (Sub.pi (e U) ⊔ Sub.pi (e V)) ≤ _
  rw [← Sub.pi_sup (U:=e U) (V:=e V),Sub.leak_pi (e _) (fun i => e U i ⊔ e V i)]
  focus_sum
  · intro i
    have hp := z.mem_hits_ival i
    exact quote_refund k (z.hits_high hp) (z.hits_has hp) (coat hp)
      (z.lensHigh .lo L H _) U V

end OAI.NumberTheory.RankCircuits.Square.Station
