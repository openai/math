module

public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import Mathlib.Basic.ENNReal.Basic

/-!
# Arithmetic height on a predicate system

Nonnegative (possibly infinite) heights satisfying the load-bearing algebraic
axioms in P1 stabilization:height-bounds that do not mention any tensor products,
windows, or passage to limits.

* Additive on direct sums.
* Zero on ⊥, ⊤, and all graphs of wire morphisms (in stabilization, rational
  coordinate graphs).
* Submodular.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.RawPP

open scoped ENNReal

variable {C : Ac.{u}}

/-- Extended nonnegative-real valued submodular height. -/
structure Height (S : RawPP C) where
  val : ∀ {X}, S.pred X → ℝ≥0∞
  bot {X} : val (⊥ : S.pred X) = 0
  top {X} : val (⊤ : S.pred X) = 0
  graph {X Y} (f : Mor X Y) : val (S.graph f) = 0
  add {X Y} (p : S.pred X) (q : S.pred Y) : val (S.prod p q) = val p + val q
  submod {X} (p q : S.pred X) : val (p ⊔ q) + val (p ⊓ q) ≤ val p + val q

variable {S : RawPP C}

instance : CoeFun (S.Height) (fun _ => {X : C} → S.pred X → ℝ≥0∞) :=
  ⟨fun h => @h.val⟩

attribute [simp] Height.bot Height.top Height.graph Height.add

@[ext]
theorem Height.ext {h k : S.Height} (e : ∀ X (p : S.pred X), h p = k p) : h = k := by
  cases h; cases k
  congr
  exact funext fun _ => funext (e _)

end OAI.NumberTheory.Langlands.RawPP
