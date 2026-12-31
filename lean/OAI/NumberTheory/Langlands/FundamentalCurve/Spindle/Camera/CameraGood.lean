module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Lined
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollColumn
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColumnSheet

/-!
# Validity on all words and columns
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
open Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

namespace Camera
variable (a : Camera U Λ H)

lemma base_good (i) : (a.base i).Good := by
  let l := a.row i
  let d := a.base i
  let t := a.rowScroll i
  have v : l.Valid := a.fair.valid i
  refine ⟨v.board,fun j => ?_,fun j => ?_,v.herm Booth.laws⟩
  · refine ⟨?_, ?_, (a.G i).mulVal _⟩
    · change (a.row i).s.reg ((a.G i).cut j).ker
      rw [(a.fits i).ker]; exact v.lo j
    · change (a.row i).s.reg ((a.G i).cut j).dom
      rw [(a.fits i).dom]; exact v.hi j
  · change sumCell l.s ((a.G i).cut j) = rk (d.block (t.k j)) • l.slope j
    rw [sumCell,(a.fits i).ker,(a.fits i).dom]
    erw [← t.mass]
    exact (l.pay j).symm

lemma spool_good (w i) : (a.spool w i).Good :=
  (a.base_good i).word w

lemma good (w c i) : (a.drum w c i).Good :=
  (a.spool_good w i).col c

lemma valid (w i) : (a.spooler w i).Valid := by
  induction w with
  | leaf => exact a.fair.valid i
  | pair u v ih jh =>
    exact (a.spoolScroll u i).valid_pair (a.spoolScroll v i) (a.spoolScroll (u.pair v) i) ih jh a.stove

lemma thick (w c i) : (a.roll w c i).Thick :=
  (a.spoolScroll w i).thick_col (a.spool_good w i) _ (a.valid w i).thick

lemma lined (w c i) : (a.roll w c i).Lined :=
  (a.thick w c i).toLined

lemma sheet (w c i) : (a.drum w c i).s.Valid :=
  (a.lined w c i).sheet

lemma spool_size (w : Tree) (i) : len C (w.eval (a.X i)) = 1 := by
  induction w with
  | leaf => exact a.unit i
  | pair u v ih jh =>
    change len C (u.eval (a.X i) ⊗ₒ v.eval (a.X i)) = _
    rw [len_tObj,ih,jh,mul_one]

lemma size (w : Tree) (c : Col) (i) :
    len C (c.eval (w.eval (a.X i))) = Fintype.card c.pos := by
  rw [lenCol,a.spool_size,mul_one]

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
