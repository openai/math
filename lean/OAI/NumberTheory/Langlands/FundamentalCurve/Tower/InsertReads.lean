module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.InsertCore
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Read all secants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith WireSys

variable {B B' : Base} [B.Valid] [B'.Valid] [B.R.Ambient] [B'.R.Ambient]
  {T : Tower B} [T.Valid] [T.product.Valid]
  {I J : Type} [Finite J] {U : UFrame I}
  {m : Map B.R B'.R} {p : Passage U (fun _ => B.R) B'.R} (d : Diagonal p m)
  {mark : Option J} {z : I → J → T.Z} (hz : T.Early z U.f mark)

variable [U.CI] [TowerCompletionAPI]

include hz

theorem insert_reads [RankQuotients.{0}] [T.SecantLaws] (pr : B.R.Pricing) :
    ∃ g : T.EmbedsAt J B' m, g.realization.Reads z d := by
  obtain ⟨_, ⟨Q⟩⟩ := (bdd_const U T.unary).exists_ul
  obtain ⟨f, hf⟩ := (hz.escapes.secant Q).exists
  obtain ⟨g, hg⟩ := insert_core d hz pr hf
  refine ⟨g, ?_, ?_⟩
  · intro S Q' f' hf' X q r hr
    obtain ⟨g', hg'⟩ := insert_core d hz pr hf'
    have h : g = g' := T.product.hom_ext fun j _ x =>
      (hg _ _ (hf j x).symm).unique (hg' _ _ (hf' j x).symm)
    subst g'
    exact hg' q r hr
  · intro j X x
    exact hg _ _ (hf j x).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
