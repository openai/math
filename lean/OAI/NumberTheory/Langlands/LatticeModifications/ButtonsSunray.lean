module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Width rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply
open scoped Classical

namespace Qty

def lit (w : Qty) : Finset ℕ :=
  Classical.epsilon fun s => ∀ i, i ∈ s ↔ ∃ k, 0 < w (i,k)

def height (w : Qty) (d : ℕ → ℕ) := ∑ i ∈ lit w, d i

variable {w : Qty} {F : Face}

lemma mem_lit (h : F.supports w) (i) : i ∈ lit w ↔ ∃ k, 0 < w (i,k) := by
  suffices ∃ s : Finset ℕ, ∀ i, i ∈ s ↔ ∃ k, 0 < w (i,k)
    from Classical.epsilon_spec this i
  refine ⟨F.slots.filter (fun i => ∃ k, 0 < w (i,k)), fun j => ?_⟩
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨k,p⟩
  exact Finset.mem_image.mpr ⟨(j,k),by_contra fun e => p.ne' (h _ e),rfl⟩

lemma lit_subset (h : F.supports w) : lit w ⊆ F.slots := by
  intro i t
  obtain ⟨k,p⟩ := (mem_lit h i).mp t
  exact Finset.mem_image.mpr ⟨(i,k),by_contra fun e => p.ne' (h _ e),rfl⟩

lemma lit_white (h : F.White w) : lit w = F.slots :=
  Finset.Subset.antisymm (lit_subset h.supports)
    fun _ t => (mem_lit h.supports _).mpr (h.positive _ t)

def path {I D : Type} [AddCommGroup D] (w : Qty) : ℚ →+ Entry I D where
  toFun r := ⟨r • w,fun _ => r • w,0⟩

  map_zero' := by
    apply Entry.ext
    · simp
    · exact funext fun _ => zero_smul ..
    · rfl
  map_add' a b := by
    apply Entry.ext
    · exact add_smul ..
    · exact funext fun _ => add_smul ..
    · exact (add_zero _).symm

end Qty
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

open PIT

def light (F : Face) (d : ℕ → ℕ) := ∑ i ∈ F.slots, d i

/-- Ray in the closed nonnegative orthant, other than zero. -/
structure Sunray (F : Face) (w : Qty) : Prop where
  supports : F.supports w
  nonneg : 0 ≤ w
  ne : w ≠ 0

variable {F G : Face} {w : Qty}

lemma Sunray.le (h : F.Sunray w) (d) : w.height d ≤ F.light d :=
  Finset.sum_le_sum_of_subset (Qty.lit_subset h.supports)

lemma Sunray.mono (h : F.Sunray w) (s : F ⊆ G) : G.Sunray w :=
  ⟨fun _ e => h.supports _ (fun m => e (s m)), h.nonneg,h.ne⟩

lemma Sunray.nonempty (h : F.Sunray w) : w.lit.Nonempty := by
  obtain ⟨⟨i,k⟩,y⟩ := Function.ne_iff.mp h.ne
  exact ⟨i,(Qty.mem_lit h.supports _).mpr ⟨k,(h.nonneg _).lt_of_ne y.symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
