module

public import OAI.NumberTheory.Langlands.LatticeModifications.Winch.Kit.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! # Sliding a pair of riders; no need for lit actions here -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Winch
open DG Supply PIT Bench Lab _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

private lemma access {ι : Type} {L : Lab ι} {V : L.Venue}
    {e : Performance V.C A} (h : V.Revel (len A) e) (x) :
    L.Access V.P.price V.P.price (e.actor x) := by
  rcases ((len A).nonneg x).eq_or_lt with g|g
  · obtain ⟨_,hz⟩ := Scene.tube_nonempty L
    have f := h.factor x hz
    erw [← g,Price.Factor.zero] at f
    exact .inr f
  · exact .inl ⟨_,fun _ hz => Price.Factor.mk_shows (h.factor x hz) g⟩

variable {I : Type} {S : Theme I} {U : UFrame I} {s : S.Show U}
    {F G : Face} {m n : S.Records} {r : ℝ} {c : Seal.Mode}
    {e : Performance (s.venue c F m).C A}
    {t : Performance (s.venue c G n).C A}
    [SealLaw] [BookLaw]

lemma shift (h : s.Admission c F m G n r)
    (ac : (s.scene F m).Acoustic c)
    (v : (s.venue c F m).Revel (len A) e)
    (w : (s.venue c G n).Revel (len A) t)
    {k : (s.scene F m).seed.Carriage A}
    (l : k.Rides ((s.scene F m).gen c).trace e.action)
    (o : k.Rides (((s.scene G n).gen c).pre
      (h.includes.seeds F.plainHead.eff)).trace t.action) :
    e.action.DSlide t.action (s.next c F m G n) := by
  have a := h.points.at_new h.source.staffed.bench h.target.staffed.bench h.admits
  have d := o.rep h.gen.some
  refine ac.move ?_ e t (access v) ?_ a.runs
    (l.tune (f := acFunctor (s.next c F m G n).rep.h) d).some
  · exact fun _ hz => h.target.ready.seated _ (h.admits.spec hz).mem
  · intro x
    rcases access w x with ⟨_,i⟩|z
    · exact Or.inl ⟨_,fun _ hz => i (h.admits.spec hz).mem⟩
    · exact Or.inr z

end OAI.NumberTheory.Langlands.LatticeModifications.Winch
