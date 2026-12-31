module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.VarReal
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle.CarrierPrice

/-!
The real AX criterion gives the required A chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

variable [Abel N] [Measured N] [TensorExact C]

namespace Shuttle

def frame (M : ModeAlg) (i : w.pos ↪ J) : (J → ℝ) →ₗ[ℝ] M.Probe w.pos where
  toFun v j := v (i j) • 1
  map_add' x y := by funext; simp [add_smul]
  map_smul' a x := by funext; simp [smul_smul]

theorem full_frame (M : ModeAlg) (i : w.pos ↪ J) : M.Full (frame M i) := by
  classical
  have e : M.focus (frame M i) 1 = 1 := by
    ext x y : 1
    simp [ModeAlg.focus, Matrix.sum_apply, frame, Pi.single_apply, Matrix.one_apply]
    by_cases h : x=y <;> simp [h,eq_comm (a:=y)]
  rw [M.full_iff,e]
  exact M.pd_one

lemma focus_frame (M : ModeAlg) (i : w.pos ↪ J) (x : Test J) :
    M.focus (frame M i) (focus 0 x) = M.focus (frame M i) x := by
  simp [ModeAlg.focus,← focus_sym, focus_apply]

variable [Nonempty w.pos] (L : S.Laws)

theorem ready (ax : S.RealAX L) (hr : r.Valid) (i : w.pos ↪ J) :
    ∃ H : Shuttle r J, H.Ready i := by
  let b : S.CutIn r.roster (bipro X) := ⟨r.map,hr.sheet.monic,hr.sheet.range⟩
  let H : Shuttle r J := ⟨S.chart L b (frame M i),M.focus (frame M i)⟩
  have sq v : H.ξ (probe 0 v) = M.square (fun j => v (i j) • 1) :=
    M.focus_probe (frame M i) v
  refine ⟨H,{
    sym := M.focus_sym _
    only := focus_frame M i
    pd := (full_frame M i).pd_focus
    square := sq
    reg := rfl
    price := fun _ _ => rfl
    closed := S.closed_chart L b _ (full_frame M i)
    sectors := H.sectors L hr rfl fun _ _ => rfl
    semi := H.semi L hr rfl (fun _ _ => rfl) fun _ h => M.psd_focus _ h
    ax := ?_
  }⟩
  have e : S.chargeForm r.roster (frame M i) = Lift.due (coeff M) X H.slope := by
    apply SeesSym.ext
    · simp [SeesSym,Stage.chargeForm_apply]
    · apply Lift.sees_due
      simp [H,slope]
    · exact H.euler i sq (focus_frame M i) hr
  have ek : coeff M = M.kappa := by
    funext a
    fin_cases a <;> rfl
  rw [← e, ek]
  exact ax _ hr.sheet.split b _ (full_frame M i)
