module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Buyer
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Enable

/-!
# Speakers
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped _root_.Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

variable {r : PIT.Station I} {x : Qty} {A : I → Tokens} {a : Client M}
  {m : I → Marker} {c : ℝ}

lemma Precise.obs_eq (q : Precise r x a) : obs r a.A = r.here x :=
  (PIT.Station.attained_of_approaches q).temper_eq

namespace Speaking

lemma buyer [PrintingKit] (q : Speaking r x a m c) : Buyer r a.A :=
  buyer_ord q.ord

lemma fresh (q : Speaking r x a m c) (t : r.Retune) :
    ∃ b : Client M, Speaking r x b m c ∧ Cell r b.A ∧
      ∀ᶠ i in r.U.f, (a.A i).width = (b.A i).width := by
  obtain ⟨B,o,f,e⟩ := ord_fresh q.ord t
  exact ⟨⟨B,a.E⟩,⟨o,q.mass⟩,f,e.mono fun _ => Eq.symm⟩

lemma replace {y B} (q : Speaking r x a m c) (o : OrdMark r y B m) :
    Speaking r y { a with A := B } m c :=
  ⟨o,q.mass⟩

lemma congr {b : Client M} (q : Speaking r x a m c) (o : OrdMark r x b.A m)
    (w : ∀ᶠ i in r.U.f, (M.bench i).rank (a.E i) = (M.bench i).rank (b.E i)) :
    Speaking r x b m c :=
  ⟨o,q.mass.congr' (w.mono fun _ h => congrArg (· * _) h)⟩

variable [PrintingKit] {h : Holders p} {D : Deck r.U} {g : I → Vacuum.RateCard}
  {S : Type*} {b : Books h.gears} {Z : Booklet h b S} {W : ℝ}

lemma income (q : Speaking r x a m c)
    (printing : Printing r D g b) (imprint : Z.Imprint r D g W) :
    Tendsto ((desk Z D W).share a) r.U.f (𝓝 (c / W)) :=
  (q.mass.div_const W).congr' (desk_share printing imprint (.ord q.ord)).symm

end Speaking
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
