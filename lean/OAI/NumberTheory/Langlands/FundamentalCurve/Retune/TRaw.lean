module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TSym

/-! Generator presentation of quadratic symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune

open Analysis.Langlands
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable (k) [Points k]
open Deco

def qRaw : Record (qSheaf k) where
  sheaf := isSheaf_q k
  raw X := Square ℝ (obj X).O
  map f := Square.map ((arrow_hom f).omap.restrictScalars ℝ)
  null x := x = 0
  π X := (obj X).qsym
  natural f := (arrow_hom f).qmap_qsym
  surj x := locally_qsym x
  kill h := h ▸ map_zero _
  ker hx :=
    (qsym_eq_iff.mp (hx.trans (map_zero _).symm)).mono fun _ _ e => e.trans (map_zero _)

variable [HaveOmega k]

def tRaw : Record (tSheaf k) where
  sheaf := isSheaf_t k
  raw X := ℕ → (obj X).QSym
  map f x i := (arrow_hom f).qmap (x i)
  null {X} := (obj X).TNull
  π X := (obj X).tsym
  natural f := (arrow_hom f).tmap_tsym
  surj x := locally_tsym x
  kill := TNull.tsym
  ker := tsym_zero_locally

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
