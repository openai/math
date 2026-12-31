module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Fine

/-!
# Δ and principal-word reserve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset

variable {S : Scheme} {d : Draft} {T : Tray} {ε : ℝ} {A : Tokens}

def Bin (d : Draft) (ε : ℝ) :=
  budget d.n * (2 * ((mesh d.n : ℝ) + thin d.n)) ≤ ε

lemma Clear.delta (g : S.Clear d T A) (f : S.Fine d T ε) (s : Stable d T ε) (b : Bin d ε) :
    (∀ x ∈ S.base d A, budget d.n * (scale d * x.q) ≤ ε) ∧
    (∀ Y ∈ S.dust d A, budget d.n * size d Y ≤ ε) := by
  constructor
  · intro _ x
    obtain ⟨t,m,x⟩ := mem_biUnion.mp x
    rcases g.either m with h|⟨_,p,l⟩
    · rw [paid_dry _ _ h,mem_singleton] at x
      rw [x]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul s.high ?_ (Rat.cast_nonneg.mpr t.pay.pos.le) (by norm_num))
        (by unfold budget; positivity)) b
      rw [← g.legible.n (g.sub m)]
      exact_mod_cast dry_cap
    · rw [p.pieces l _ x]
      exact f.piece
  · intro _ y
    obtain ⟨_,m,y⟩ := mem_biUnion.mp y
    rcases g.either m with h|⟨_,p,l⟩
    · rw [grains_dry _ _ h] at y
      exact (notMem_empty _ y).elim
    · rw [p.grain_size l y,p.shape]
      exact f.size _ p.slot

lemma reserve {R : Tokens} (a : R ⊆ A) (p : R.Plain) (low : R.width ≤ A.width) :
    ∃ X, Principal A X ∧ R ⊆ X := by
  have w : 0 ≤ Tokens.width (A \ R) := by rw [Tokens.width_sdiff a]; exact sub_nonneg.mpr low
  obtain ⟨Y,h⟩ := Tokens.has_principal w
  refine ⟨Y ∪ R, ⟨union_subset (h.subset.trans sdiff_subset) a,h.plain.union p,?_,?_⟩,
    subset_union_right⟩
  · rw [Tokens.width_union (disjoint_sdiff_self_left.mono_left h.subset),
      h.width,Tokens.width_sdiff a,sub_add_cancel]
  · intro t m _ _ e
    by_cases k : t ∈ R
    · exact mem_union_right _ k
    · exact mem_union_left _ (h.marks t (mem_sdiff.mpr ⟨m,k⟩) _ _ e)

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
