module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail.Boxcar
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
import OAI.NumberTheory.Langlands.AG.Op.PoincareSweep
import OAI.NumberTheory.Langlands.AG.StrongIso

/-! Sweep through a pair of linked rails. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}
  {T I Y W : Space k} {beam : I ⟶ T} {tie : Y ⟶ T} {seat : W ⟶ I}
  {start : T ⟶ latSpace p k n E} {M : (isoJet.gd p k n E (range a t)).Action start}
  {r : MarkRange w a t l} {s : MarkRange u a t l}
  (R : Rail σ r beam tie seat M)


variable [ChowBM k] [Biv (Space k)] [JetAcyclic p k n E]

lemma swing (hr : BRep R.leg) (c : Op R.leg) :
    (R.mark c).base R.read_cart = (R.run c).base R.cartW := by
  unfold mark run
  rw [Op.base_base,Op.base_base]
  have e := R.motion.onRelative.base_swing R.cart (arrow p k σ r) rfl hr
    ((JetAcyclic.acyclic (range_pos r)).src.base (pb.isPullback ..)) c
  exact (c.base_congr R.read_tie (arrow_tgt ..).symm).trans e

variable [ChainOrientation p k n E] [JetOrientation p k n E]
    [MarkerOrientation p k n E]

def ticket : Op Y.toPt →ₗ[ℚ] Op R.out :=
  Op.poincare (returnLeg.orient ..) R.beta

variable [MarkerOrientationLaws p k n E]

omit [JetAcyclic p k n E] [ChainOrientation p k n E] [JetOrientation p k n E] in
lemma calibrated : R.beta.Calibrated (-(jetDim n E l : ℤ)) :=
  (MarkerOrientationLaws.calibrated r bounded.ι_mapsBounded).base R.stop R.portal_cart


variable [ChainOrientationLaws p k n E] [JetOrientationLaws p k n E] [MarkProper p k n E]

omit [JetAcyclic p k n E] in
lemma ticket_post (hr : BProper R.leg) (y : Op Y.toPt) :
    bounded.pd t l (y.post R.stop rfl) = (R.ticket y).post R.node R.cartW.w.symm :=
  Op.poincare_post (returnLeg.strong_orient ..) (MarkerOrientationLaws.calibrated r bounded.ι_mapsBounded)
    bounded.proper.rep R.calibrated (hr.base R.cartY) R.cartW.w.symm R.portal_cart rfl y

variable [JetHomotopy p k n E] [LoftLaw p k n E]
  {R} {S : Rail σ s beam tie seat M}

lemma Linked.sweep (z : R.Linked S) (hr : BRep R.leg) (hs : BRep S.leg)
    {c : Op R.leg} {d : Op S.leg} (e : R.emit c = S.emit d)
    (x : Op (bounded p k σ u a).toPt) :
    R.ticket (x.thenAs (S.mark d) rfl) =
      (R.run c).thenAs ((bounded.pd t l x).base S.cartW.flip) rfl :=
  Op.poincare_sweep (returnLeg.strong_orient ..) (MarkerOrientationLaws.calibrated s bounded.ι_mapsBounded)
    bounded.proper.rep (returnLeg.strong_orient ..) R.calibrated
    (hs.base S.cartA) (hr.base R.cartA) (hs.base S.cartY)
    S.cartW.flip rfl z.symm.base z.portal_cart z.beta
    (by rw [z.read]; exact S.read_cart)
    (z.symm.run hs hr e.symm)
    ((S.swing hs d).symm.trans (Op.base_congr _ z.read.symm rfl)) x

end OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
