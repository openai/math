module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.PreOpen
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Opens
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.LowLine
import OAI.NumberTheory.Langlands.Inviting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Common negative twist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

private theorem reframeFrom {R : Arith} {X Y : R.G} (M : Form X) (e : IsoA X Y) :
    (M.reframe e).Interval M := by
  simpa [← Form.reframe_trans] using (M.reframe e).interval_reframe e.symm

private theorem twistInterval {R : Arith} {X Y : R.G} {M : Form X} {N : Form Y}
    (i : R.UnitForm) (h : M.Interval N) :
    (i +ᵥ M).Interval (i +ᵥ N) := by
  rw [Form.vadd_def,Form.vadd_def]
  exact (reframeFrom ..).trans (((Form.Interval.refl _).tensor h).trans (Form.interval_reframe ..))

private theorem bundle_back {R S : Arith} (m : Map R S) (hm : m.CutExact) (g : m.g.IsEquiv)
    {X : R.G} {D : Form X} {Y : S.G} {M : Form Y} (h : (m.form D).Interval M) :
    ∃ Z : R.Bundle, Nonempty (IsoA (m.c Z.obj) M.rep.obj) := by
  obtain ⟨_,⟨e⟩⟩ := g.essSurj Y
  obtain ⟨N,t⟩ := hm.interval_back g (h.trans (M.interval_reframe e.symm))
  have q : M.rep.form.reframe e.symm = (m.bundle N.rep).form := by
    rw [M.form_rep]
    exact t.symm
  rw [Form.reframe_eq_iff,Bundle.integral_form,Bundle.integral_form] at q
  exact ⟨N.rep,⟨(q.1.liftIso q.2).symm⟩⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {S : Scene y L .loss} {U : Scene y L .all}
    (h : S.Good) (k : U.Good)

include h k

theorem Scene.Good.common : S.Common U := by
  intro f hf l
  obtain ⟨full,surj,_⟩ := h.opens k _ f hf
  have g : f.g.IsEquiv := ⟨full,hf.map.faithfulG,surj⟩
  suffices ∃ j : Label y L .all, ∀ i : Label y L .all, i.pat ≤ j.pat →
      ∀ X ∈ l, ∃ Z : S.R.Bundle, Nonempty (IsoA (f.c Z.obj) (U.line i +ᵥ X.form).rep.obj) by
    obtain ⟨j,hj⟩ := this
    exact ⟨j ⊓ 0,inf_le_right,hj _ inf_le_left⟩
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons X _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨V,E,hE⟩ := k.generates.forms X.form
    obtain ⟨p,hp⟩ := hf.low k E
    refine ⟨j ⊓ p,fun i hi => List.forall_mem_cons.mpr ⟨?_,hj i (hi.trans inf_le_left)⟩⟩
    obtain ⟨D,r⟩ := hp i (hi.trans inf_le_right)
    have t := twistInterval (U.line i) hE
    rw [← r] at t
    exact bundle_back hf.map.toMap (hf.cutExact h k) g (D := D)
      ((Form.interval_reframe _ (f.giso V)).trans t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
