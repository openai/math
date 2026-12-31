module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Realization.ActiveCriterion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.InsertReads
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.EarlyClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Insertion theorem (prescribed diagonal)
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

variable [U.CI] [TowerCompletionAPI] [RankQuotients.{0}] [T.SecantLaws]
  [SecondCountableTopology T.K] [LevelSourceAPI] [PersistenceAPI]

include hz

theorem insert (pr : B.R.Pricing) (hm : B.Preserves B' m) :
    ∃ f : T.EmbedsAt J B' m, f.realization.Reads z d ∧
      (∀ y, mark = some y → (f.realization.active y).Valid) ∧
      (mark = none → f.realization.AllClear) := by
  obtain ⟨f,hf⟩ := insert_reads d hz pr
  let e := f.realization
  have : e.Valid := ⟨(inferInstance : B'.Valid), d.strong, hm⟩
  have h (j : J) (hj : mark ≠ some j) {X} (q : T.unary.pred X) :
      (e.F.bundle X).Clear (e.cut (T.axis j q)) := by
    obtain ⟨_,hc,hy⟩ := (d.bridge _).early_clear T.complete.dense T.complete.scales q
      (hz.tendsto j hj)
    exact (hf.axis j q).unique hc ▸ hy
  refine ⟨f,hf,?_,fun hm => e.allClear fun j _ q => h j (by simp [hm]) q⟩
  rintro y rfl
  refine e.active_valid (fun j ne _ q => h j (by simpa using Ne.symm ne) q) ?_
  intro X q
  have hc := hf.axis y q
  simp only [hz.here y rfl, RightAct.act_one_app] at hc
  exact (hc.unique (d.cut _ _)).trans (e.strong.wireEmb_app _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
