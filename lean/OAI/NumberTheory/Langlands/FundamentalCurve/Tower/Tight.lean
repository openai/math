module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.EarlyClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tight
public import OAI.NumberTheory.Langlands.WireSys.ULFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic

/-!
# All early-secant product cuts are tight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith WireSys

variable {B B' : Base} [B.Valid] [B'.Valid] [B.R.Ambient]
  {T : Tower B} [T.Valid] [T.product.Valid]
  {I J : Type} [Finite J] {U : UFrame I}
  {m : Map B.R B'.R} {p : Passage U (fun _ => B.R) B'.R} (d : Diagonal p m)
  {mark : Option J} {z : I → J → T.Z} (hz : T.Early z U.f mark)

variable [TowerCompletionAPI] [U.CI]

include hz d

omit [T.product.Valid] [Finite J] [U.CI] in
theorem tight_axis (j : J) {X : B.R.N} (q : T.unary.pred X) :
    Tight U (fun _ => B.R.ofN X) (fun i => (T.D.action.act (z i j) q).val) := by
  have h : ∃ y, (d.bridge (B.R.ofN X)).Cut
      (fun i => (T.D.action.act (z i j) q).val) y := by
    by_cases e : mark = some j
    · simp only [hz.here j e, RightAct.act_one_app]
      exact ⟨_, d.cut (B.R.ofN X) q.val⟩
    · obtain ⟨y, hy, -⟩ := (d.bridge (B.R.ofN X)).early_clear T.complete.dense
        T.complete.scales q (hz.tendsto _ e)
      exact ⟨y, hy⟩
  obtain ⟨_, hy⟩ := h
  exact hy.visible_iff.mp (Bundle.visible_of_dense _ _)

theorem tight_product (pr : B.R.Pricing)
    {S : WireSys B.R.N} {Q : UL U (fun _ => T.unary) S}
    {f : (T.prod J).Emb S} (hf : T.IsSecant z Q f)
    {X} (q : (T.prod J).pred X) (r : I → T.unary.pred X) (hr : Q.cls r = f q) :
    Tight U (fun _ => B.R.ofN X) (fun i => (r i).val) := by
  let τ := pr.quoted.toTariff.pull T.D.sub.incl
  obtain ⟨V, hV, hτ⟩ := Q.exists_tight τ
  have ev {Y} (s : I → T.unary.pred Y) :
      V.mem (Q.cls s) ↔ Tight U (fun _ => B.R.ofN Y) (fun i => (s i).val) :=
    (hτ s).trans pr.tight_iff
  have g : ⊤ ≤ f.comap V := by
    rw [← T.product.generated]
    refine Sub.attain_le (iSup_le fun j _ _ hx => ?_) (f.attainClosed_comap hV)
    obtain ⟨x, rfl⟩ := hx
    change V.mem (f (T.axis j x))
    rw [hf j x, ev]
    exact tight_axis d hz j x
  rw [← ev, hr]
  exact show (f.comap V).mem q from g trivial

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
