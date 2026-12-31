module

public import OAI.NumberTheory.Langlands.Swap
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Stable stages via spectators (statement)

Paper 7 Wave G1, G3. Here we use saturation on rows (enough in the
application), so a fixed-point spectator enlargement is available
without any subsequent completion, and we can assert every new
point comes from an old point after padding.
-/

@[expose] public section

noncomputable section

universe u v

namespace OAI.NumberTheory.Langlands.LMS

/-- Countably directed under divisibility up to row iso. -/
def HasSpectators (C : Ac) [Tensor C] [Rows C] : Prop :=
  ∀ A : ℕ → Row C, ∃ B : Row C, ∀ k, ∃ E, Nonempty ((A k * E).Iso B)

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ}

/-- Every new point has a spectator after which the padded point is old. -/
def Embedding.Framed {S T : LMS C} (f : S.Embedding T) : Prop :=
  ∀ ⦃A⦄ (x : T A), ∃ B, ∃ y : S (A * B), f y = T.mul x 0

/-- Extension of stage with weak decrease in heights. -/
structure Stage.Ext (U V : Stage C n) where
  gen : U.G.Embedding V.G
  loc (i) : (U.L i).Embedding (V.L i)
  solar (i) {A} (x : U.G A) : loc i (U.R i x) = V.R i (gen x)
  le {A} (x : U.G A) : V.ht.h (gen x) ≤ U.ht.h x

structure Stage.Ext.Framed {U V : Stage C n} (f : U.Ext V) : Prop where
  gen : f.gen.Framed
  loc (i) : (f.loc i).Framed

/-- See `haveStabilize` in StabilizeClosure. -/
class HaveStabilize : Prop where
  extend {C : Ac.{u}} [Tensor C] [Rows C] (h : HasSpectators C)
      {I : Type v} {n : I → ℝ} (U : Stage C n) :
    ∃ V : Stage C n, V.Stable ∧ ∃ f : U.Ext V, f.Framed

end OAI.NumberTheory.Langlands.LMS
