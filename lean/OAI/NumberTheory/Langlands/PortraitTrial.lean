module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedFormal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.TrialBasic

/-! Exact sampling of trial lengths. -/

noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith ArithmeticShtukas

variable {R : Arith} [SlopeTensor R] {v : R.Place} [v.Central]

public lemma ArithmeticIntersections.Arith.Place.redActual_mark (A : R.B) (d t : ℝ) :
    v.redActual d A (v.redMark (-d) 0 t A) = (tau t _).range := by
  let X := win d (v.formalT A)
  have hX := v.forget_local X
  have hz := v.torsSub.incl_exact
  apply v.forgetSb.injective
  rw [show v.forgetSb (v.redActual d A _) = _ from (v.redActual d A).symm_apply_apply _,
    ← v.forget_sub, hz.sub_range, v.forget_tau_max,
    ← (v.triv (-max t 0) hX).hom_epic.range_seq, v.triv_param_lower (le_max_right ..)]
  let Y := (R.obj A)
  change (v.slide (-d) (0 - max t 0) (-d) 0 Y).range = (v.lower (-max t 0) (v.tail d Y)).range
  rw [zero_sub,
    ← (v.proj_epic (-d) (-max t 0) Y).range_seq,
    ← ((v.shift_exact (-max t 0)).map_epic (v.cutTail_epic d Y)).range_seq (v.lower ..),
    v.proj_slide le_rfl (neg_nonpos.mpr (le_max_right ..)), v.lower_nat,
    Place.cutTail, Place.lower, Mor.seq_assoc, IsoA.hom_inv_seq]

namespace LatticeModifications.SkySample

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  (s : SkySample v C) (d : ℝ)

@[expose] public def pullRed :
    (v.redPP (-d) 0).Hom
     ((v.formalT.toAF.seq (win d)).seq s.F.toAF).rankPP.toRawPP where
  app {X} x := s.F.sub (v.redActual d X x)
  app_top {_} := by rw [map_top, AF.sub_top]
  app_bot {_} := by rw [map_bot, AF.sub_bot]
  app_sup x y := by rw [map_sup, s.h.exact.sub_sup]
  app_inf x y := by rw [map_inf, s.h.exact.sub_inf]
  app_map f x := s.h.exact.sub_push ((win d).map (v.formalT.map f)) (v.redActual d _ x)
  app_pre f x := s.h.exact.sub_pull ((win d).map (v.formalT.map f)) (v.redActual d _ x)

public lemma pullRed_mark (t : ℝ) (X : R.B) :
    s.pullRed d (v.redMark (-d) 0 t X) = (tau t _).range := by
  obtain ⟨u, hu⟩ := s.h.assoc t
  unfold pullRed
  dsimp only
  rw [Place.redActual_mark, s.h.exact.sub_range, hu, (u.app _).hom_epic.range_seq]
  rfl

public lemma rk_pullRed {A : R.B} (x : (v.redPP (-d) 0).pred A) :
    rk (s.pullRed d x) = s.e.redLen (-d) 0 x := by
  rw [← s.e.sb_redActual]
  let y := v.redActual d A x
  exact ((len C).rk_monic (s.h.exact.map_monic y.incl_monic)).trans (s.k y.obj)

variable [LengthComplete C] [GenericKit.{0}] [NeutralTensor R] [v.canSpec.Good]

public lemma readTrial {V : R.N → Type} {I : Type} {X}
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → R.wires.pred Y) (age : I → ℝ) :
    rk (t.read (S := (s.projection.toAF.seq (win d)).rankPP.toRawPP)
      (fun {Y} i => genRed d (v.canSpec.spGen s.h.toLocalExact (R.ofN Y) (x i)))
      (fun i => (tau (age i) _).range)) =
    s.e.trialLen v.canSpec d R.nIncl t x age := by
  apply Eq.trans _ (s.rk_pullRed d (v.canSpec.trial (-d) 0 R.nIncl t x age))
  symm
  refine congrArg rk ?_
  refine ((s.pullRed d).pull R.nIncl).app_read_of t ?_ ?_
  · intro Y i
    exact (v.canSpec.genRed_spGen s.h.toLocalExact (R.ofN Y) (x i) d).symm
  · intro Y i
    exact s.pullRed_mark d (age i) (R.nIncl Y)

variable {s} [TensorMeasured (FG C)]
  {S : R.wires.Sub} {r : Still S.sys s.projection}

public theorem Portrays.staged (h : s.Portrays r) : r.Staged s.e := by
  intro V I X d t x age
  unfold Portrays at h
  simp only [Still.cut, h]
  exact s.readTrial d t (fun i => S.incl (x i)) age

end LatticeModifications.SkySample
end OAI.NumberTheory.Langlands
