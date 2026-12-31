module

public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Regularity at external cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] {D : Degree L} {x y : L}

variable [RankCC L]

lemma Neutral.slice' (h : D.Neutral) (xy : x ≤ y) (hx : D x = 0) (hy : D y = 0) :
    (D.slice' xy).Neutral := by
  have eq (z : RankIcc xy) : D.slice' xy z = D z.val := by
    rw [slice'_apply D (by simp [hx]) (by simp [hy]), hx]
    simp
  exact ⟨fun z => (eq z).trans_le (h.1 _), (eq _).trans hy⟩

lemma Neutral.regular (h : D.Neutral) (hx : D x = 0) : D.Regular x := by
  refine ⟨by simp [hx], ?_, ?_⟩
  · rw [(h.slice' bot_le D.bot hx).hn_eq_zero]
    exact (0 : Score2 _).2
  · rw [(h.slice' le_top hx h.2).hn_eq_zero]
    exact (0 : Score2 _).2

end OAI.NumberTheory.Langlands.Degree

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark Fam

namespace External

variable {D : DivSys} {F : Fam D} [Scene F] [F.Sound] [BasicAPI] [AxisAPI]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E] [CutOK E]
variable (e : External F E)

lemma regular_inc {x} (hx : Supported x) : F.Regular (F.gen (e.inc x)) :=
  fun i => (F.neutral i).regular (e.axis_inc hx i)

lemma regular (he : e.Exact) {x} (hx : Supported x) : F.Regular (e.rankHom he x) :=
  e.regular_inc hx

end External

end OAI.NumberTheory.Langlands.BlochKato.Section
