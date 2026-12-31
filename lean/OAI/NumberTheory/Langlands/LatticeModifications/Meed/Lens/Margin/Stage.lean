module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Loci

/-! # Stage properties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens
variable [FlagAPI] {F : Lens p X n} {M : s.Lat}
  {D b : ℕ} (hq : F.Margin M D b) (σ : Sig b n)
include hq

lemma Margin.stage_stable (h : F.Calm M D) : G.Stable (F.stage M D σ) :=
  .iUnion fun _ => .iUnion fun _ => hq.stable h _

lemma Margin.stage_closed : IsClosed (F.stage M D σ) :=
  hq.closed (S := {τ | ¬σ < τ}) fun _ _ h hm hk => hm (hk.trans_le h)

lemma Margin.stage_closure : closure (F.locus M D σ) ⊆ F.stage M D σ :=
  closure_minimal (Set.subset_iUnion₂ (s := fun τ (_ : ¬σ < τ) => F.locus M D τ)
    σ (lt_irrefl _)) (hq.stage_closed σ)

lemma Margin.stage_open {Y : Space k} (f : Y ⟶ X) (h : Set.range (ptMap f) ⊆ F.stage M D σ) :
    IsOpen (ptMap f ⁻¹' F.locus M D σ) := by
  let S := {τ | ¬σ ≤ τ}
  have closed := hq.closed (S := S) fun _ _ e hm hk => hm (hk.trans e)
  convert closed.isOpen_compl.preimage (continuous_ptMap f) using 1
  ext y
  obtain ⟨τ, hτ, ht⟩ := Set.mem_iUnion₂.mp (h (Set.mem_range_self y))
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · rintro e ⟨i, hi, e'⟩
    obtain rfl := (hq.partition _).unique e e'
    exact hi le_rfl
  · intro neg
    have le : σ ≤ τ := by_contra fun e => neg ⟨τ, e, ht⟩
    exact (le.eq_or_lt.resolve_right hτ).symm ▸ ht

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
