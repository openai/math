module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Reprints.LinotypeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-!
# Comparing passbooks by a common matrix

A slight variant of `Under` (width transfer). Here
we have no change of widths but don't yet know that the new passbook
is sold. Transfer through a common showcase as there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Collapse Lab

variable {σ : Type} {L : Lab σ} {A : Scene L}
  {d : Direction L} {p : A.Passbook d}
  {M : Lab d.desk.ι} {V : Venue M}
  {m : Seal.Mode} {n : ℕ}


namespace Scene.Passbook

/-- Reprint via compatible displays out of one common seed venue. -/
theorem reprints [Price.InitialAPI] [BookLaw] [SealLaw]
    (a : A.Ready) (safe : d.old.Safe L M)
    (hp : p.Valid m n) (sold : A.SoldAt m p.till.home d.old p.seed 1)
    {q : A.Passbook d} (t : q.till.Valid n)
    {F G} (f : p.till.Showcase V F) (g : q.till.Showcase V G)
    {x : A.seed.Rep V.C.Obj} (i : Nonempty (x.post F.h ≅ p.seed))
    (j : Nonempty (x.post G.h ≅ q.seed))
    (marks : ∀ e, ∃ k : Mark V.C, k.BacksMap (p.till.mark e) F ∧ k.BacksMap (q.till.mark e) G) :
    q.Reprints p m n := by
  let := hp.finite
  have lic := f.staffed.license safe
  have lic' := t.staffed.license hp.license.safe
  have sold' : A.SoldAt m V d.old x 1 := by
    apply (a.soldAt_leg lic hp.license (f.leg.restrict safe)).mpr
    simpa only [mul_one] using sold.of_iso i.some.symm
  have soldq := ((a.soldAt_leg lic lic' (g.leg.restrict safe)).mp sold').of_iso j.some
  rw [mul_one] at soldq
  refine ⟨⟨hp.finite, t, soldq.sold⟩, soldq, ?_⟩
  intro s h
  have coin : F.collect 1 (p.till.register.pay s) = G.collect 1 (q.till.register.pay s) := by
    -- Piecewise signatures agree on the common showcase.
    refine Till.Signed.eq ?_ t g h.sound
      ((hp.valid.register.charge_pay h.sound).collect F 1)
    intro e b c r hr
    obtain ⟨k,pf,pg⟩ := marks (r • e)
    refine ⟨k, pg, f.leg.sign f.staffed (f.license hp.valid.toReady) pf ?_⟩
    rw [Venue.promote_id]
    exact (hp.valid.ink h.sound c hr).sign
  have th := t.register.through_old h
  refine Tender.tender_eq ?_ a lic' th
  apply Tender.of_iso _ j.some
  apply (a.tender_leg lic lic' (g.leg.restrict safe) th).mp
  rw [← coin]
  exact (a.tender_leg lic hp.license (f.leg.restrict safe)
    (hp.valid.register.through_old h)).mpr ((hp.tender s).of_iso i.some.symm)

end Scene.Passbook
end OAI.NumberTheory.Langlands.LatticeModifications
