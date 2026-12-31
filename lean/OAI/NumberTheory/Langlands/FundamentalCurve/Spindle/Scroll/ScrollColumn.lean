module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollEnergy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Interference
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumColCall
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColumnSheet

/-!
# Heat under column copies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}

open scoped ENNReal
namespace Scroll
variable (a : Scroll d) (h : d.Good)
include h

omit [Abel N] [Measured N] [TensorMeasured C] [Booth S] [LengthComplete C] in
lemma due (x y) : a.wrap.due x y = d.s.euler (M.square x) (M.square y) -
    ∑ j, rk (d.block j) * charge (d.μ j) x y := by
  rw [Sleeve.due,← a.k.sum_comp (fun j => rk (d.block j) * charge (d.μ j) x y)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change a.F.mass i * _ = _
  rw [← a.mass]
  by_cases t : a.F.mass i = 0
  · simp [t]
  · rw [a.slope h t]

omit h [Abel N] [Measured N] [TensorMeasured C] [Booth S] [LengthComplete C] in
lemma col_block (d : Drum S ι X Y) (c : Col) (j) :
    rk ((d.col c).block j) = Fintype.card c.pos * rk (d.block j) := by
  rw [Drum.block,← (d.col c).g.range, Drum.block, ← d.g.range]
  change rk ((c.grade d.g).cut j).range = _
  rw [copyRel.grade, copySize]

variable (v : d.s.Valid) {c : Col} (b : Scroll (d.col c))
include v

omit [LengthComplete C] in
lemma due_col (x y) : b.wrap.due x y = Fintype.card c.pos * a.wrap.due x y := by
  erw [b.due (h.col c),a.due h]
  erw [eulerCol v c]
  rw [mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [col_block,mul_assoc]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma tension_col {P : M.Sq d.s.slot} (hp : M.PSD P) :
    b.wrap.tension P = a.wrap.tension P * Fintype.card c.pos := by
  have m : ((d.col c).price P).Multiple (d.price P) (Fintype.card c.pos) := {
    size := by rw [Sb.rk_top,Sb.rk_top,lenCol,mul_comm]
    total := by simp [Drum.price,h.cash_top,(h.col c).cash_top]
    call' t := by rw [h.col_call c hp,mul_comm]
  }
  rw [← b.fuel (h.col c) (sheetCol v c) hp,← a.fuel h v hp,m.fuel (by positivity)]
  simp

omit v in
lemma thick_col (t : a.wrap.Thick) : b.wrap.Thick := by
  have v : d.s.Valid := t.sheet
  have l := b.lined (h.col c) (sheetCol v c)
  obtain ⟨P,hp,hf⟩ := t.finite
  refine ⟨l,P,hp,(l.bounded_iff hp.psd).mp ?_⟩
  rw [a.tension_col h v b hp.psd]
  exact ENNReal.mul_ne_top ((t.toLined.bounded_iff hp.psd).mpr hf) (by simp)

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
