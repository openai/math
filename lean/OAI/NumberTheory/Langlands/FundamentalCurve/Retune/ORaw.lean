module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DownReal

/-! Generator presentation of Ω. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable (k) [Points k] [HaveOmega k]
open Deco

def oRaw : Record (underReal (Ω k)) where
  sheaf := underReal_isSheaf _ (isSheaf_omega k)
  raw X := Expr (obj X)
  map f := Expr.map (arrow_hom f)
  null := Null _
  π _ := Expr.realize
  natural f := (arrow_hom f).omap_realize
  surj x := omega_locally x
  kill := (Expr.realize_eq_zero _).mpr
  ker {X x} hx := by
    refine Locally.all fun Y f => (Expr.realize_eq_zero _).mp ?_
    rw [← (arrow_hom f).omap_realize]
    exact (congrArg (arrow_hom f).omap hx).trans (map_zero _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
