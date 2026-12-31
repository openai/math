module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse

/-!
# Awards on a ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

private lemma Atlas.Readable.mist
    {A : Atlas r h} {Z : Type} {z : Booklet h A.b Z}
    {X : Cord A.d} {U : I → Tokens} {w : Bobbin X U} {x}
    (j : A.Readable z w x)
    {hit} (k : Bay.Mist A.D r.F z hit)
    {f g : Fee Z} (hf : Fair f) (hg : Fair g) (p : hit f g) :
    let τ := w.arm z A.D.epoch id
    X.Below (τ.pay f) (τ.pay g) := by
  refine (j.loss (j.pay_fair id hf) (j.pay_fair id hg)).trans ?_
  rw [← map_zero (Bud.bill r.U), Bud.lot_eq_bill]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [j.page,k _ _ hf hg p] with i v t
  exact (t _ v).symm

namespace Current

variable {allows : Province l → Prop}
  (k : Current Q allows) (rain : Rain Q)
  [PrintingKit] [PeriodKit]

include k rain

lemma awards {u b} (g : Promising e.toAirspace e.P u b)
    {H J : Qty} (left : hue Q false H = u) (right : hue Q true J = u) :
    ∃ v : Vista e, v.u = u ∧ v.b.Good ∧ v.b.Weakens b ∧
      (stage Q allows).Awards v H J := by
  obtain ⟨row,b',good,bd,sun⟩ := g
  obtain ⟨t,ht,well⟩ := rain.wells _ (Set.finite_range row.depot)
  let v : Vista e := ⟨u,row,t,b'⟩
  refine ⟨v,rfl,good,bd,sun _ ht Ω,?_,?_,?_⟩
  · exact fun hx f w => k.root (d := false) f hx (hue_width left w)
  · intro _ _ hy g w
    refine ⟨k.root (d := true) g hy (hue_width right w), ?_⟩
    exact (k.quoted (d := true) g).mist well
  · intro _ _ _ _ _ _ _ d _ _ _ _
    exact (k.standing.split.stitch k.standing.valid d).mist rain.beats

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
