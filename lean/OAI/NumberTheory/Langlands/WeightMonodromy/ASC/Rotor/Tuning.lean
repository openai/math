module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveDegree
import OAI.NumberTheory.Langlands.GaussianPair

/-! Discharging the raw stability and breeze hypotheses. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN

variable {R : Arith} [Ambient R] {S : Static} {M : Mount S R} {K : GField}

theorem Drum.stable [ChargeTensorAPI] (h : M.Valid) (d : Drum R K) : d.Stable h := by
  intro A B p x _
  rw [raw, link_port, raw]
  exact congrArg Neg.neg (M.r.d_weave ..)

theorem breeze {C : Climate S} (h : C.Valid) : Breeze C where
  toValid := h
  tag_law := by
    intro A B p t
    let x := readLine C.G p.piece t
    have hm : ((C.embed x).pairLaw (C.embed x)).map Prod.fst =
        ProbabilityTheory.gaussianReal 0 ((C.embed x).pair (C.embed x)).toNNReal :=
      (h.gaussianPair x x).map_fst
    rw [show C.embed x = C.tag p t from (h.tag_eq p t).symm, ← Score2.pairing_eq,
      h.pairing_tag, ← sq] at hm
    rw [((C.tag p t).realizes_fst (C.tag p t)).law, Score.law_pairGrid]
    exact hm

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
