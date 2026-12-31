module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.Flying
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.Support
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Chip

/-!
# Pinned criterion via charged and uncharged sliding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons

open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [Abel N] [Measured N] [LengthComplete C]
variable {S : Stage M N C} (H : S.Horizons) (hl : S.Laws)

variable {H hl}

open Slide

private theorem all_play [Theorem.{0,0,0}] [ChargedTheorem.{0,0,0}]
    {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
    {K : Kite M ι L} {A} (l : K.Laws) (ha : K.Bounded A) (hf : K.Flying A)
    (x) : (K.room x).Valid where
  D_ge := le_rfl
  e_linear X Y t := (l.e_add _ X (t • Y)).trans (congrArg (_ + ·) (l.e_smul _ Y t))
  herm _ := l.herm
  agree _ := l.agree x
  closed _ := l.closed
  weak G Y hy hx hg fin :=
    let P : K.Play G Y A := ⟨l, ha, hf, hg, hy, fin⟩
    P.weak hx
  chip G Y hy hx hg fin :=
    let P : K.Play G Y A := ⟨l, ha, hf, hg, hy, fin⟩
    P.chip hx

theorem Flying.pinned [Theorem.{0,0,0}] [ChargedTheorem.{0,0,0}]
    (hf : H.Flying hl) : H.Pinned hl := by
  classical
  intro σ _ w E r hr Z s x h hx
  obtain ⟨f,hf',e⟩ : ∃ f : M.Probe w.pos → S.Deg w E, (∀ y, H.Here y (f y)) ∧ f x = h := by
    choose h' hhere using H.total w E
    refine ⟨(fun y => if y = x then h else h' y), fun y => ?_, by simp⟩
    by_cases e : y = x
    · simpa [e] using hx
    · simpa [e] using hhere y
  subst h
  obtain ⟨A,ha,b⟩ := H.kite_bound hl s hf'
  exact all_play (H.kite_laws hl s hf') ha (hf hr s hf' A ha.nonneg b) x

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons
