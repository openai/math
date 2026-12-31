module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Reading at an evaluation

Given arithmetic realization on wires, specialize in the chamber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open ArithmeticIntersections Arith
open scoped Ac

variable [RankQuotients.{0}]
variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
variable {R : Arith} {v : Place R}
variable (e : v.Eval) (s : Specialization v) {F : TFun C R.B}
variable (f : S.Emb (R.wireOver F)) (d : ℝ)

/-- Reading the window of duration d. -/
@[instance_reducible]
def chamber : WinRead S where
  toRankPP := (e.chamber (-d) 0).pull F.toAF
  ten := (e.chamberTensor (-d) 0).pull F
  sp x := e.atSp s (-d) 0 (f x)
  mark t := ⟨fun X => e.mark (-d) 0 t (F X), fun g => (e.mark (-d) 0 t).stable (F.map g)⟩

theorem chamber_sp (x : S.pred X) :
    (chamber e s f d).sp x = e.atSp s (-d) 0 (f x) := rfl

theorem chamber_mark (t : ℝ) (Y : C) :
    (chamber e s f d).mark t Y = e.mark (-d) 0 t (F Y) := rfl

universe u w

theorem chamber_val {V : C → Type u} {I : Type w}
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (age : I → ℝ) :
    (chamber e s f d).val t x age =
      e.trialLen s d F.toAF t (fun j => f (x j)) age := by
  rw [Place.Eval.trialLen_eq_len_trial]
  rfl

omit [RankQuotients] in
include f in
theorem rank_map_wire (Y : C) : R.rank (R.gen (F Y)) = S.mass Y := by
  rw [f.mass_eq]
  exact ((len R.G).sb_top (R.gen (F Y))).symm

theorem chamber_good [s.Good] [EvalRank] [RedSpTensor] [ChamberGrade] :
    (chamber e s f d).Good d := by
  have w : width (-d) 0 = max d 0 := by simp [width]
  let o := e.obsOver s (-d) 0 F
  exact {
    sp_top := by
      intro X
      change o.sp (f ⊤) = _
      rw [RawPP.Hom.app_top, SpMap.sp_top]
    inc := fun g _ _ h => o.inc g ((f.app_map g _).symm.trans_le (f.toHom.mono h))
    rk_sp := by
      intro X x
      refine (o.len (f x)).trans ?_
      exact congrArg₂ (· * ·) w (f.rk_app x)
    sp_cyl := by
      intro Y X x
      simp only [chamber_sp, f.app_cyl]
      exact e.atSp_wire_cyl s (-d) 0 F Y (f x)
    rk_cyl := by
      intro Y X x
      change (e.chamber (-d) 0).len
        (((e.chamberTensor (-d) 0).pull F).cyl Y x) = _
      rw [TensorPP.pull_cyl]
      rw [RawPP.Length.map_iso_hom, e.chamber_len_cyl, rank_map_wire f]
      rfl
    cyl_mark := e.wire_cyl_mark (-d) 0 F
    anti := fun _ _ h X => e.antitone_mark (-d) 0 h (F X)
    rk_mark := fun t X => (e.len_mark (-d) 0 t (F X)).trans (by rw [w, rank_map_wire f]) }

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
