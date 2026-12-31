module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
Unary placement on graphs.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Shadow
open scoped Ac

theorem edge {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : Scope C}
    (e : S.Emb T.sys) {X Y} (p : S.pred (bip X Y)) :
    (∃ f, T.graph f = e p) ↔
      let q := S.pre bip.fst ⊥ ⊓ S.pre bip.snd ⊤
      p ⊓ q = ⊥ ∧ p ⊔ q = ⊤ := by
  dsimp only
  rw [← e.injective.eq_iff (b := ⊥), ← e.injective.eq_iff (b := ⊤)]
  simp only [e.app_inf, e.app_sup, e.app_pre, e.app_top, e.app_bot]
  constructor
  · rintro ⟨f, h⟩
    rw [← h]
    exact ⟨T.F.graphSb_inf (T.val f), T.F.graphSb_sup (T.val f)⟩
  · rintro ⟨h, k⟩
    exact T.F.of_complement _ h k

variable {k : Type} [Field k] {n : ℕ}
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {M : Mosaic T n} {C : Fan.Chart T n} {D : Dock T k}

public theorem axis (i : Fin n) (d : D.Valid) {X Y} {f : B.R.view.A X Y}
    (h : D.U.W.rat f) (M : Mosaic T n) (C : Fan.Chart T n) :
    ∃ g, (D.venue M C).Single i g f ∧
      M.graph g = T.axis i ⟨B.R.view.graph f, d.horizontal h⟩ := by
  let p : T.unary.pred _ := ⟨B.R.view.graph f, d.horizontal h⟩
  obtain ⟨g, t⟩ := (edge (T := M.S) (M.incl.comp (T.axis i)) p).mpr
    ((edge (T := B.R.view) T.D.sub.incl p).mp ⟨f, rfl⟩)
  have e : M.graph g = T.axis i p := by
    rw [WireLens.graph, t]
    exact M.round ..
  refine ⟨g, fun j => ?_, e⟩
  change C.incl j (M.graph g) = _
  rw [e, C.axis]
  exact congrArg C.Q.cls (funext fun m =>
    (T.D.eval_of_mem _ (d.horizontal h)).symm.trans (d.tr _ h))

section

variable {E : Ac.{0}} [Tensor E] {S Z : Scope E} {U : Studio S k}
  {V : U.Hall Z n} {a : V.Action}

public theorem link (d : U.Valid) (t : a.Law) (i : Fin n)
    (w : U.pool.Word) (f : S.A (U.obj w) (U.obj w)) (h : U.W.rat f)
    (g : Z.A (U.obj w) (U.obj w)) (r : V.Single i g f) :
    a.axis i (U.panel.put w f) = V.put w g := by
  refine (t.axis i ((d.good.pres w).rat_iff.mpr h)).eq ?_
  exact ⟨w, g, _, r, rfl, funext fun p => ((d.good.pres w).tr (p i) h).symm⟩

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
