module

public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Flat presentations

A useful density condition for diagonal windows: two subsystems suffice to
approximate all cuts, even by presentations of a special shape in which
**both** operations are exact upon specialization to any window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open Filter

variable {C : Ac} [Tensor C] {S : WireSys C}

/-- Presentation as a preimage of a join. -/
structure Merge (H K : S.Sub) (X : C) where
  Y : C
  f : Mor X Y
  left : S.pred Y
  right : S.pred Y
  left_mem : H.mem left
  right_mem : K.mem right

variable {H K : S.Sub} {X : C}

namespace Merge

variable (m : Merge H K X)

/-- Output of the presentation. -/
def out : S.pred X :=
  S.pre m.f (m.left ⊔ m.right)

/-- The two operations are preserved. Use `m.Flat (T := ...) σ` if needed
for inference. -/
structure Flat {T : RawPP C} (σ : ∀ {Z}, S.pred Z → T.pred Z) : Prop where
  joint : σ (m.left ⊔ m.right) = σ m.left ⊔ σ m.right
  final : σ m.out = T.pre m.f (σ m.left ⊔ σ m.right)

end Merge

/-- A class of presentations suffices for approximation up to spectators;
common arbiters (so in particular for simultaneous finite families). -/
def FlatDense (H K : S.Sub) (P : ∀ {X}, Merge H K X → Prop) : Prop :=
  ∃ l : Filter C, l.NeBot ∧
    (∀ᶠ Q in l, 0 < S.mass Q) ∧
    ∀ ⦃X⦄ (x : S.pred X) (ε : ℝ), 0 < ε → ∀ᶠ Q in l,
      ∃ m : Merge H K (X ⊗ₒ Q), P m ∧ dist (S.ten.cyl Q x) m.out ≤ ε * S.mass Q

namespace FlatDense

variable {P P' : ∀ {Z}, Merge H K Z → Prop}

theorem mono (h : FlatDense H K P)
    (le : ∀ ⦃Z⦄ (m : Merge H K Z), P m → P' m) :
    FlatDense H K P' := by
  obtain ⟨l, hl, hq, hm⟩ := h
  refine ⟨l, hl, hq, fun X x ε hε => ?_⟩
  filter_upwards [hm x ε hε] with Q hQ
  obtain ⟨m, hp, he⟩ := hQ
  exact ⟨m, le m hp, he⟩

theorem approx (h : FlatDense H K P) (x : S.pred X) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : C, 0 < S.mass Q ∧
      ∃ m : Merge H K (X ⊗ₒ Q), P m ∧ dist (S.ten.cyl Q x) m.out ≤ ε * S.mass Q := by
  obtain ⟨l, hl, hq, hm⟩ := h
  exact (hq.and (hm x ε hε)).exists

theorem approx_family (h : FlatDense H K P) {I : Type*} [Finite I]
    {Z : I → C} (x : ∀ i, S.pred (Z i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : C, 0 < S.mass Q ∧ ∀ i,
      ∃ m : Merge H K (Z i ⊗ₒ Q), P m ∧ dist (S.ten.cyl Q (x i)) m.out ≤ ε * S.mass Q := by
  obtain ⟨l, hl, hq, hm⟩ := h
  exact (hq.and (eventually_all.mpr fun i => hm (x i) ε hε)).exists

end FlatDense
end OAI.NumberTheory.Langlands.FundamentalCurve
