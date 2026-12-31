module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# Transfer a constant-cost cover to other sites carrying the same items

No global choice of representatives needed. Use greedy tightening.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SaleBook

open Filter

variable {I : Type} {U : UFrame I} [U.CI] {S : Sound U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  [Serre.Available.{0}]
  {X : ∀ i, C i}
  {A B : I → Type*} {L : SaleBook S X A} {M : SaleBook S X B}

lemma covers_of_matching {a : S.Pic X}
    {s : Set (Σ i, A i)} {t : Set (Σ i, B i)} {c : ℝ}
    (h : L.book.surface.Covers a (U.sees s) (fun _ => c))
    (k : ∀ᶠ i in U.f, ∀ y, ⟨i,y⟩ ∈ t → ∃ x, ⟨i,x⟩ ∈ s ∧
      L.item i x c = M.item i y c ∧ L.mass i x = M.mass i y) :
    M.book.surface.Covers a (U.sees t) (fun _ => c) := by
  obtain ⟨z,e,g⟩ := (covers_sees.mp h).tight (H := max c 0) (.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [hx])
  refine Tight.covers (fun ε he => ?_) e
  filter_upwards [g ε he,k] with i hz hi y
  by_cases hy : ⟨i,y⟩ ∈ t
  · obtain ⟨x,hx,eq,b⟩ := hi y hy
    simpa [hy,hx,eq,b] using hz x
  · rw [Set.indicator_of_notMem hy,M.item_free _ _ le_rfl]
    rw [gap_eq_zero.mpr bot_le]
    exact (mul_pos he (mul_pos (S.width_pos i) (M.mass_pos i y))).le

end OAI.NumberTheory.Langlands.LatticeModifications.SaleBook
