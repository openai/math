module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection
public import OAI.NumberTheory.Langlands.AG.Ideal

/-!
# Actual arcs from finite tests
Paper 4 (approximation for insertion).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection

open _root_.CategoryTheory AG Space

/-- Bringing an arc onto an actual zero locus with finite control of
coordinates, closed point and other prices (below the test depth). -/
class VerifyAPI (k : Type) [Field k] : Prop where
  replaceMany {X : Space k} (q : Inspection X)
    {J : QIdeal X} (hJ : J.FG) {s : Set (QIdeal X)} (hs : s.Finite)
    (h : ∀ I ∈ s, (I : QIdeal X).FG) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ValEnv k), IsAlgClosed A.K →
      ∀ (a : q.space A.R) (d : ℝ), 0 < d →
        D * d ≤ A.vIdeal (J.val (q.over.app a)) →
      ∃ b : q.space A.R, q.Near A d a b ∧ J.val (q.over.app b) = ⊥ ∧
        ∀ I ∈ s, I.val (q.over.app a) ≠ ⊥ → A.vIdeal (I.val (q.over.app a)) < d →
          I.val (q.over.app b) = I.val (q.over.app a)
variable {k : Type} [Field k] {X : Space k}

theorem actual [VerifyAPI k] (q : Inspection X)
    {J : QIdeal X} (hJ : J.FG) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ValEnv k), IsAlgClosed A.K →
      ∀ (a : q.space A.R) (d : ℝ), 0 < d →
        D * d ≤ A.vIdeal (J.val (q.over.app a)) →
      ∃ b : q.space A.R, q.Near A d a b ∧ J.val (q.over.app b) = ⊥ := by
  obtain ⟨D,hD,h⟩ := VerifyAPI.replaceMany q hJ Set.finite_empty (by simp)
  refine ⟨D,hD,?_⟩
  intro A hA a d hd he
  obtain ⟨b,hb,hb',_⟩ := h A hA a d hd he
  exact ⟨b,hb,hb'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection
