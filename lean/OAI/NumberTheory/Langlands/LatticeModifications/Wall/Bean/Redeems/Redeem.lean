module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Redeeming a primitive-price inspection

Numerical interface to the geometric approximation in the tropical
insertion in paper 4. At a node, the prices of the determinants indexed
by a finite set `A` must be realizable jointly. This file abstracts
the assertion, leaving the intended physical meter bill as an opaque
predicate (`test`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean

variable {Z B I A : Type*} [Fintype A]

/-- Enough reach and small prices allow us to redeem the prices by
a meter satisfying a test at the given depth. -/
def Redeems (w : Bean Z B I) (χ : B → A → ℝ) (D : ℝ) (z : Z)
    (test : I → (A → ℝ) → ℝ → Prop) : Prop :=
  ∀ (n : w.Node) (d : ℝ), 0 < d → D * d ≤ w.reach z n →
    (∀ b, w.x z b (w.F.idx n) ≤ d) →
    ∃ f : A → ℝ, (∀ a, 0 ≤ f a) ∧
      (∀ b, w.x z b (w.F.idx n) = ∑ a, χ b a * f a) ∧
      test (w.F.idx n) f d

variable {w : Bean Z B I} {χ : B → A → ℝ} {D D' : ℝ} {z : Z}
  {test test' : I → (A → ℝ) → ℝ → Prop}

lemma Redeems.mono (h : w.Redeems χ D z test) (hD : D ≤ D')
    (ht : ∀ i f d, test i f d → test' i f d) : w.Redeems χ D' z test' := by
  intro n d hd hr hx
  obtain ⟨f,h₁,h₂,h₃⟩ := h n d hd ((mul_le_mul_of_nonneg_right hD hd.le).trans hr) hx
  exact ⟨f,h₁,h₂,ht _ _ _ h₃⟩

variable {V : Type*} [LinearOrder I]

-- Numerical variant of Bean.Exact.deliver.
lemma Redeems.deliver (h : w.Redeems χ D z test) (hD : 0 < D)
    (hw : w.Law)
    {T : V → I → ℝ} {ε P u : ℝ} (tr : w.Trial T ε P u)
    {C : ℝ} (ck : w.K ^ 2 ≤ C) (cp : D * C ≤ P)
    {y : V → I → ℝ} (hy : w.Between z u y)
    (n : w.Node) (i : I)
    (here : w.ready T P u z n (w.F.idx n))
    (range : (¬ w.F.idx n < i) → w.ready T P u z n i)
    (small : ∃ v, ∀ v', y v' (w.F.idx n) ≤ w.K * T v (w.F.idx n)) :
    ∃ d, 0 < d ∧ (∀ v, C * T v i * u ≤ d) ∧
      (∀ v, C * T v (w.F.idx n) * u ≤ d) ∧
        ∃ f : A → ℝ, (∀ a, 0 ≤ f a) ∧
          (∀ b, w.x z b (w.F.idx n) = ∑ a, χ b a * f a) ∧
          test (w.F.idx n) f d := by
  obtain ⟨v,hv⟩ := small
  have through : w.ready T P u z n i := by
    by_cases lt : w.F.idx n < i
    · intro r
      have e : T r i ≤ T r (w.F.idx n) :=
        (le_mul_of_one_le_left (tr.hier.pos ..).le (by norm_num : (1:ℝ) ≤ 4)).trans
          (tr.hier.drop r lt)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (tr.K_pos.trans tr.prec).le) tr.money.le).trans (here r)
    · exact range lt
  let d := w.reach z n / D
  have deep (j) (r : w.ready T P u z n j) (v') : C * T v' j * u ≤ d := by
    apply (le_div_iff₀' hD).mpr
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp (tr.hier.pos ..).le)
      tr.money.le).trans (r v')
  have pos : 0 < d :=
    (mul_pos (mul_pos ((sq_pos_of_pos tr.K_pos).trans_le ck) (tr.hier.pos ..)) tr.money).trans_le
      (deep i through v)
  refine ⟨d,pos,deep i through, deep _ here, h n d pos
    (by unfold d; rw [mul_div_cancel₀ _ hD.ne']) ?_⟩
  intro b
  refine (hw.x_le hy b v _).trans (le_trans ?_ (deep _ here v))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ tr.money.le
  refine (mul_le_mul_of_nonneg_left (hv v) tr.K_pos.le).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right ck (tr.hier.pos ..).le

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
