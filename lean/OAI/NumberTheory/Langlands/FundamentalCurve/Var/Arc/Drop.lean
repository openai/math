module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Surface

/-!
# Drop budgets

Whenever two states are comparable by an elementary move, the weight of
any structural rule is nonincreasing (a separate result). Sorting implies
a completion estimate: on all pairs satisfying that inequality, a *drop*
in a PPE weight can be budgeted against drops for primitive weights. This
file isolates the formal calculus.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc
variable (D)

def Weaker (i : m.Emb n) (j : m.Emb d) : Prop :=
  ∀ ⦃E⦄ (T : Rule m E), Rule.Structural D.S T → T.weight D.S j ≤ T.weight D.S i

def Budgets (T : Rule m E) (g : M.Sq m.A.pos → ℝ) : Prop :=
  ∀ ⦃n d⦄ (i : m.Emb n) (j : m.Emb d), D.Green n → D.Green d → D.Weaker i j →
    T.weight D.S i - T.weight D.S j ≤ g (D.cov i) - g (D.cov j)

def Controlled (T : Rule m E) : Prop :=
  ∃ g, LocallyLipschitzOn {x | x.IsHermitian} g ∧ D.Budgets T g

variable {D}

theorem Weaker.refl (i : m.Emb n) : D.Weaker i i := fun _ _ _ => le_rfl

theorem Weaker.trans {i : m.Emb n} {j : m.Emb d} {k : m.Emb l}
    (h : D.Weaker i j) (g : D.Weaker j k) : D.Weaker i k :=
  fun _ _ ht => le_trans (g _ ht) (h _ ht)

theorem Weaker.pair (i : m.Emb n) (r : Machine D.P) (hr : D.Green r) :
    D.Weaker i (i.trans (.left n r)) :=
  fun _ _ ht => (Rule.weight_pair D.scene ht i r (D.jewel.positive hr)).le

theorem Weaker.iso (i : m.Emb n) (u : n.Iso d) : D.Weaker i (i.trans u.emb) :=
  fun _ _ ht => (Rule.weight_iso _ D.scene ht.natural i u).le

namespace Controlled

variable {T : Rule m E} {U : Rule m F}

theorem exact_of (g : M.Sq m.A.pos → ℝ)
    (lip : LocallyLipschitzOn {x | x.IsHermitian} g)
    (eq : ∀ {n} (i : m.Emb n), D.Green n → T.weight D.S i = g (D.cov i)) :
    D.Controlled T := by
  refine ⟨g, lip, ?_⟩
  intro n d i j hi hj _
  rw [eq i hi, eq j hj]

theorem bot : D.Controlled (⊥ : Rule m E) :=
  exact_of (fun _ => 0) (LocallyLipschitz.const _).locallyLipschitzOn (fun i _ => Rule.weight_bot _ i)

theorem amplify (ht : D.Controlled T) (V : Sb F) : D.Controlled (T.amplify V) := by
  obtain ⟨g, hg, hw⟩ := ht
  refine ⟨fun x => rk V * g x, ?_, ?_⟩
  · apply locallyLipschitzOn_iff_restrict.mpr
    have k (r : ℝ) : LocallyLipschitz (r * ·) :=
      (ContinuousLinearMap.mul ℝ ℝ r).lipschitzWith.locallyLipschitz
    exact (k _).comp hg.restrict
  · intro n d i j hi hj h
    rw [Rule.weight_amplify, Rule.weight_amplify, ← sub_mul, ← mul_sub, mul_comm (rk _)]
    exact mul_le_mul_of_nonneg_right (hw i j hi hj h) ((len N).sb_nonneg _)

theorem sort (st : Rule.Structural D.S T) (su : Rule.Structural D.S U)
    (ht : D.Controlled T) (hu : D.Controlled U) (f : Mor E F) :
    D.Controlled (Rule.sortLo f T U) ∧ D.Controlled (Rule.sortHi f T U) := by
  obtain ⟨g, hg, wg⟩ := ht
  obtain ⟨k, hk, wk⟩ := hu
  refine ⟨⟨_, hg.add hk, ?_⟩, ⟨_, hg.add hk, ?_⟩⟩ <;>
    intro n d i j hi hj h <;>
    linarith [wg i j hi hj h, wk i j hi hj h,
      Rule.weight_sort D.S T U f i, Rule.weight_sort D.S T U f j,
      h _ (st.sortLo su f), h _ (st.sortHi su f)]

end Controlled

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
