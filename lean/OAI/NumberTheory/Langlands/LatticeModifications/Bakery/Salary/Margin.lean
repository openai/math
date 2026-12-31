module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Valid.Wide

/-!
# Label compatibility and width margin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall Lab

namespace Salary

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

variable (a : Salary s v Q)

lemma width_label (u b) :
    a.price.width (a.bill.label (u,b)) = a.price.pigment u := rfl

lemma fee_label (u b) : a.price.fee (a.bill.label (u,b)) = a.fee b := rfl

lemma label_here (x b) : a.bill.label (s.here x,b) = qr (Q.ledger.label x b) :=
  funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma label_add (u' u b) : a.bill.label (u+u',b) = a.bill.label (u,b) + Q.hor u' := by
  rw [show (u+u',b) = (u,b)+(u',0) from Prod.ext rfl (add_zero _).symm, map_add]
  change _ + Q.costs.pair (u',qr 0) = _
  rw [map_zero]
  rfl

lemma relief (d : Q.E) :
    a.bill.label (0,-d.val) = Orchard.Prices.relief Q d := by
  rw [← map_zero s.here, label_here, Q.label_relax]; rfl

variable {a}

namespace Valid

variable (h : a.Valid)
include h

lemma ledger : Q.ledger.Valid :=
  h.healthy.valid_ledger h.one

lemma heading : Q.ledger.heading.Valid s.F :=
  h.ledger.heading

lemma wide {x u} (hx : s.F.White x) (hu : s.here x ≤ u) :
    a.q.Zone u 0 :=
  ⟨h.whole.awake, (h.align u).symm ▸ h.wide_mono (h.wide_here hx) hu⟩

lemma fee_nonneg {b} (hb : b ∈ Q.costs.E) :
    0 ≤ a.fee b :=
  h.tiler.nonneg.mpr (Q.costs.eff ⟨b,hb⟩).effective

lemma fee_valid {b} (hb : b ∈ Q.costs.E) :
    a.orchard.Valid (a.fee b) :=
  ⟨h.tiler.mem _, fun _ => h.fee_nonneg hb⟩

lemma fits {x b u} (l : Q.ledger.live x b) (hu : s.here x ≤ u) :
    a.price.Fits (a.bill.label (u,b)) := by
  apply a.price.of_silver
  · exact h.wide_mono (h.wide_here (h.heading.bright l).1) hu
  rw [← add_sub_cancel (s.here x) u, label_add, label_here]
  exact ((Q.live_iff).mp l).2.1.add (h.healthy.hor_silver (sub_nonneg.mpr hu))

lemma live {x b u} (l : Q.ledger.live x b) (hu : s.here x ≤ u) :
    a.orchard.Live (a.q.shape (u,0)) (a.fee b) := by
  rw [h.align]
  exact h.tiler.toGood.live (h.fits l hu)

lemma recipe : a.recipe.Valid Q.ledger.heading where
  white z := z.1
  valid z := h.fee_valid z.2
  wide z _ i := h.wide z.1 i.1
  live l := ⟨h.heading.bright l,fun _ i => h.live l i.1⟩
  relief e := ⟨rfl,h.fee_nonneg e⟩

lemma bill : a.bill.Valid Q.ledger.heading where
  tiler := h.tiler
  width _ _ := (h.align _).symm
  fee _ _ := rfl
  fits l _ i := h.fits l i.1
  relief := a.relief
  eff d := d.2

end Valid

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
