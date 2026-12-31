module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Lined
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumReg
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficePile
import OAI.NumberTheory.Langlands.GradeRank

/-!
# The vertical price through a scroll
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C]
variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}

namespace Scroll
variable (a : Scroll d) (h : d.Good)
include h

lemma net (i) : a.F.mass i • d.μ (a.k i) = d.s.g (a.F.hi i) - d.s.g (a.F.lo i) := by
  rw [a.mass,← h.net,sumCell,a.lo,a.hi]

lemma slope {i} (m : a.F.mass i ≠ 0) : a.wrap.slope i = d.μ (a.k i) := by
  simpa only [← a.net h i,inv_smul_smul₀ m] using
    (show a.wrap.slope i = (a.F.mass i)⁻¹ • (d.s.g (a.F.hi i) - d.s.g (a.F.lo i)) from rfl)

variable [LengthComplete C]

lemma same (i P) (x : a.F.Cell i) :
    M.eval (a.wrap.slope i) P * rk x = M.eval (d.μ (a.k i)) P * rk x := by
  by_cases m : a.F.mass i = 0
  · have : rk x = 0 := le_antisymm ((rk_mono (le_top (a := x))).trans_eq m) (rk_nonneg _)
    simp [this]
  · rw [a.slope h m]

lemma localV (i P) :
    (d.localPrice P (a.k i)).Link (a.wrap.priceV i P) (a.slip i) where
  onto := (a.slip i).surjective
  le := (a.slip i).le_iff_le
  rk' := a.size i
  reg _ := Iff.rfl
  fee x _ := by
    simp only [Drum.localPrice,Sleeve.priceV,shelf,Office.shift,cellPrice,feeCell,M.sub_eval]
    erw [a.same h,a.stamp,a.lo,a.size]
    rfl

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

omit [LengthComplete C] in
lemma lined (v : d.s.Valid) : a.wrap.Lined := by
  refine ⟨v,?_⟩
  intro k
  induction k using Fin.cases with
  | zero => rw [FlagChain.cut_zero]; exact bBot _
  | succ i =>
    change d.s.reg (a.F.hi i)
    rw [← a.hi]; exact (h.cell _).hi

lemma profile {P} (hp : M.PSD P) (t) :
    (d.price P).call [] t = ∑ i, (a.wrap.priceV i P).call [] t := by
  rw [h.call hp [] (by simp),← a.k.sum_comp]
  exact Finset.sum_congr rfl fun i _ => ((a.localV h i P).simpleCall _).symm

lemma fuel (v : d.s.Valid) {P} (hp : M.PSD P) : (d.price P).fuel' = a.wrap.tension P := by
  rw [Sleeve.tension_eq]
  refine Office.pile (fun i => ((a.lined h v).goodV hp i).toIsRaw) (a.profile h hp) ?_ ?_
  · simp only [FlagChain.rk_top_cell,FlagChain.sum_mass,Sb.rk_top,d.g.len_eq]
  · simp [Sleeve.topV,Drum.price,h.cash_top]

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
