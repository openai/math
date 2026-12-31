module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Retune

/-!
# Buyers and fresh replacement
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped _root_.Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

variable {r : PIT.Station I} {A B : I → Tokens} {x : Qty} {m : I → Marker}

lemma obs_congr (e : ∀ᶠ i in r.U.f, (A i).width = (B i).width) :
    obs r A = obs r B :=
  funext fun c => congrArg lim (map_congr (EventuallyEq.fun_comp e (fun x => r.here x c)))

lemma obs_nonneg (a : Buyer r A) : 0 ≤ obs r A := fun c =>
  ge_of_tendsto (tendsto_pi_nhds.mp a.attained.tendsto c) (a.plain.mono fun _ h =>
    Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ ht => (h.dry ht).nonneg _))

lemma Cell.lane (a : Cell r A) :
    ∀ᶠ i in r.U.f, ∃ l, ∀ b ∈ (A i).pay, b.lane = l := by
  filter_upwards [a] with i hi
  obtain ⟨p,hp⟩ := hi
  exact ⟨p.lane,fun b hb => by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    rw [Token.pay_lane,hp t ht]⟩

lemma obs_ord (a : OrdMark r x A m) (z : r.pad = 0) : obs r A = r.here x :=
  PIT.Station.variety_eq (PIT.Station.variety_near a.width) z

lemma ord_fresh (a : OrdMark r x A m) (t : r.Retune) :
    ∃ B, OrdMark r x B m ∧ Cell r B ∧ ∀ᶠ i in r.U.f, (B i).width = (A i).width := by
  obtain ⟨_,b,h⟩ := t.replace a.toMark
  exact ⟨_,b,h.mono (fun _ z => ⟨_,z.1⟩),h.mono fun _ => And.right⟩

variable [PrintingKit]

lemma buyer_ord (a : OrdMark r x A m) : Buyer r A :=
  ⟨PrintingKit.ord a,PIT.Station.attained_near a.width⟩

lemma Noble.buyer (n : Noble r A) : Buyer r A := by
  rcases n with ⟨_,_,o⟩|f
  · exact buyer_ord o
  · exact f.1

variable {h : Holders p} {D : Deck r.U} {c : I → Vacuum.RateCard} {b : Books h.gears}

lemma obs_payment (a : Buyer r A) (z : Printing r D c b) :
    Tendsto (fun i => r.here (A i).pay.width) r.U.f (𝓝 (obs r A)) :=
  (PrintingKit.claims z).width a.toPlainPage a.attained.tendsto

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
