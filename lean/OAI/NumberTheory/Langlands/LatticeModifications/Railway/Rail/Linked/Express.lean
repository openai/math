module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail.Riding
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose

/-! From rail sweep to correspondences. -/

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
  {R : Rail σ r beam tie seat M}

  {S : Rail σ s beam tie seat M}

namespace Linked
variable (z : R.Linked S)
include z

def both : T ⟶ pair p k w u :=
  pair.lift R.leg S.leg (R.src.trans S.src.symm) z.tgt

lemma both_swap : z.both ≫ pair.swap .. = z.symm.both := rfl

lemma both_src : z.both ≫ pair.fst .. ≫ chain.src .. = start := R.src

variable [ChowBM k] [Biv (Space k)] [ProperCancel (Space k)] [PairProper p k n E]

lemma proper_both (hr : BProper R.leg) : BProper z.both :=
  .of_comp hr (pair.fst_proper p k w u).rep

lemma proper (hr : BProper R.leg) : BProper S.leg :=
  ((z.proper_both hr).comp (.iso (pair.swap ..))).comp (pair.fst_proper ..)


def mail (c : Op R.leg) : Corr p k w u :=
  c.post z.both rfl

section
variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

lemma rel_mail (hr : BProper R.leg) (c : Op R.leg) :
    Corr.rel (z.mail c) = (R.emit c).post z.both z.both_src :=
  Op.thenAs_post _ _ (chain.orient_strong ..).rep (z.proper_both hr)
    (pair.fst_proper ..).rep rfl rfl R.src z.both_src

lemma transpose_mail (hr : BProper R.leg)
    {c : Op R.leg} {d : Op S.leg} (e : R.emit c = S.emit d) :
    Corr.transpose (z.mail c) = z.symm.mail d := by
  apply Corr.rel_injective
  rw [Corr.rel_transpose,z.rel_mail hr,z.symm.rel_mail (z.proper hr),e]
  exact Op.post_post _ (z.proper_both hr) (.iso (pair.swap ..))
    ((pair.fst_proper ..).rep.comp (chain.orient_strong ..).rep) _ _ z.symm.both_src

end

variable [MarkProper p k n E]

lemma act_mail (hr : BProper R.leg) (c : Op R.leg)
    (x : Op (bounded p k σ w a).toPt) :
    bounded.act (z.mail c) x = (x.thenAs (R.mark c) rfl).post S.stop rfl := by
  let f := pair.fst p k w u
  let j := bounded.path p k σ w a
  let A := bounded.after p k σ w u a
  let q : Y ⟶ pb f j := pb.lift (tie ≫ z.both) R.stop R.cartY.w
  have cart : IsPullback tie q z.both (pb.fst ..) :=
    .of_bot R.cartY rfl (pb.isPullback ..)
  have e : q ≫ A = S.stop := by
    have : Mono (bounded.path p k σ u a) := by unfold bounded.path; infer_instance
    exact (cancel_mono (bounded.path ..)).mp S.cartY.w
  have hp := pair.fst_proper p k w u
  have hb := hp.base (pb.isPullback f j)
  have ha : BProper A := .of_comp (hb.comp bounded.proper) bounded.proper.rep
  have h := z.proper_both hr
  erw [bounded.act,LinearMap.flip_apply,Op.bind_apply,mail,
       Op.post_base _ h hp.rep _ cart rfl R.cartY, Op.thenOp,
       Op.thenAs_post _ _ bounded.proper.rep (h.base cart) hb.rep _ _ rfl rfl,
       Op.post_post _ (h.base cart) ha bounded.proper.rep _ _ rfl]
  exact congrArg (fun j => (x.thenAs (R.mark c) rfl).post j rfl) e


variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

lemma express (hr : BProper R.leg) (c : Op R.leg)
    (x : Op (bounded p k σ u a).toPt) :
    bounded.pd t l (bounded.act (Corr.transpose (z.mail c)) x) =
      ((R.run c).thenAs ((bounded.pd t l x).base S.cartW.flip) rfl).post R.node R.cartW.w.symm := by
  have hs := z.proper hr
  let d := (chain.orient ..).divide S.src (R.emit c)
  have e : R.emit c = S.emit d := ((chain.orient_strong ..).then_divide hs.rep S.src _).symm
  erw [z.transpose_mail hr e,z.symm.act_mail hs,R.ticket_post hr,z.sweep hr.rep hs.rep e]

end Linked
end OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
