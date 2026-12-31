module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Glyph
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Spin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Resolution, answers and action law on the category with restricted wires

The translation law proof follows `WireSys.SubRightAct.ScalesDegree.Translate` and
`WireSys.SubRightAct.Translate` for all wires.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys

variable {R : Arith} [R.NeutralTensor]
    (W : WireClass R) {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct (TimeGroup G))

structure Illustrated : Prop extends W.Spin D where
  answers : W.Canonical D.sub
  scale (z X) :
    (W.deck D.sub).H.deg ((W.turn D z).c X) = z.scale * (W.deck D.sub).H.deg X
  oneIso : Nonempty ((W.turn D 1).Iso (.id _))
  seqIso (z t) : Nonempty (((W.turn D z).seq (W.turn D t)).Iso (W.turn D (z*t)))

variable {W D}

/-- Along any regular, degree-scaling continuous action. -/
theorem illustrated [ResolutionAPI false] [RegularResolutionAPI]
    [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI]
    (r : D.sub.Regular) (s : D.ScalesDegree) (c : D.IsContinuous) :
    W.Illustrated D := by
  have h := W.spin D r s c
  have v := h.good.toValid
  refine ⟨h,h.toBody.canonical,?_,?_,?_⟩

  · intro z X
    obtain ⟨m,l,a⟩ := v.lift v le_rfl (W.restrictEmb (D.action.act z))
      (a := z.scale) (fun {Y} p _ => by
        have e := s z (D.sub.incl_mem (W.unwrap p))
        rw [D.eval_incl] at e
        exact e)
    have k := (W.translate_scaled v s z).1
    obtain ⟨i⟩ := ((W.turn D z).nonempty_iso_iff m v.generates (by simp) (by simp)).mpr (by
      intro Y p
      obtain ⟨q,rfl⟩ := v.full p
      exact (k q).trans (l q).symm)
    refine ((W.deck D.sub).H.deg_iso (i.c.app X)).trans ((a X).trans ?_)
    rw [zero_mul,add_zero]
    rfl
  · apply (BasedTMap.nonempty_iso_iff _ _ v.generates (by simp) (by simp)).mpr
    intro X p
    erw [BasedTMap.id_toBasedAddMap, BasedAddMap.id_cut]
    exact h.rotate_one p
  · intro z t
    apply (BasedTMap.nonempty_iso_iff _ _ v.generates (by simp) (by simp)).mpr
    intro X p
    rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut]
    change W.rotate D t (W.rotate D z p) = W.rotate D (z*t) p
    apply (W.display D.sub).injective
    erw [h.turns, h.turns, h.turns, D.eval_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
