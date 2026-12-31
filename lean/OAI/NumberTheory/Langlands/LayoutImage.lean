module

public import OAI.NumberTheory.Langlands.Defect
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.Layout.Align
import Mathlib.Tactic.Linarith

/-!
# The image of a layout block

In normalized sequences with vanishing-defect layouts
the following is a sufficient criterion for two layouts to asymptotically align:
the block images intersect in a family spanning up to vanishing codimension.

The criterion need not be necessary. The image accounts for exact data (ungraded,
including multiple values). In particular it could happen that the images do not
span at all, e.g. in a layout whose pack is only defined on a general-position
hyperplane, and whose blocks are lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Layout

variable (L : Layout X ι)

/-- Image of a block, including multiple values. -/
def image (i : ι) : Sb X := L.pack.push (L.split.block i)

theorem image_le_range (i) : L.image i ≤ L.pack.range :=
  L.pack.push_le_range _

theorem image_le_map (f : ι → κ) (i) : L.image i ≤ (L.map f).image (f i) :=
  L.pack.push_mono (L.split.block_le_part (s := f ⁻¹' {f i}) rfl)

@[simp] theorem image_post (R : RelA X Y) (i) :
    (L.post R).image i = R.push (L.image i) := L.pack.seq_push ..

@[simp] theorem image_layout (S : Split X ι) (i) : S.layout.image i = S.block i :=
  RelA.refl_push _

end Layout

variable {ℓ : Length C ℝ} {δ ε : ℝ}

namespace Length

/-- Span up to codimension. -/
def Spans (ℓ : Length C ℝ) (A : ι → Sb X) (δ : ℝ) : Prop :=
  ∀ B : Sb X, (∀ i, A i ≤ B) → ℓ X - ℓ.sb B ≤ δ

namespace Spans

variable {A : ι → Sb X}

theorem nonneg (h : ℓ.Spans A δ) : 0 ≤ δ := by simpa using h ⊤ (fun _ => le_top)

theorem mono (h : ℓ.Spans A δ) (hle : δ ≤ ε) : ℓ.Spans A ε :=
  fun B hb => (h B hb).trans hle

theorem of_le {A' : ι → Sb X} (h : ℓ.Spans A δ) (hle : ∀ i, A i ≤ A' i) : ℓ.Spans A' δ :=
  fun B hb => h B fun i => (hle i).trans (hb i)

theorem via {A' : κ → Sb X} (h : ℓ.Spans A δ)
    (hle : ∀ B, (∀ j, A' j ≤ B) → ∀ i, A i ≤ B) : ℓ.Spans A' δ :=
  fun B hb => h B (hle B hb)

theorem of_sup (u : Finset ι) (h : ℓ X - ℓ.sb (u.sup A) ≤ δ) : ℓ.Spans A δ :=
  fun _ hb => (sub_le_sub_left (ℓ.sb_mono (Finset.sup_le fun i _ => hb i)) _).trans h

theorem sup [Fintype ι] (h : ℓ.Spans A δ) : ℓ X - ℓ.sb (Finset.univ.sup A) ≤ δ :=
  h _ fun i => Finset.le_sup (Finset.mem_univ i)


theorem push (h : ℓ.Spans A δ) (f : Mor X Y) :
    ℓ.Spans (fun i => f.push (A i)) (δ + (ℓ Y - ℓ.rk f)) := by
  intro B hb
  have hc := h (f.pull B) fun i => Mor.push_le_iff.mp (hb i)
  have hm : ℓ.sb (B ⊓ f.range) ≤ ℓ.sb B := ℓ.sb_mono inf_le_left
  linarith [ℓ.sb_pull f B, ℓ.ker_add_rk f]

end Spans
end Length

namespace Layout

/-- Images aligning on enough common elements. -/
theorem Aligns.of_image [Finite ι] {L L' : Layout X ι}
    (hs : ℓ.Spans (fun i => L.image i ⊓ L'.image i) δ)
    (h : 4 * (L.defect ℓ + L'.defect ℓ) + 2 * δ ≤ ε) :
    L.Aligns ℓ L' ε := by
  let R := (L.pack ≫ᵣ L'.pack.flip).core L.split L'.split
  have hv : ℓ X - ℓ.sb (L.pack.push R.dom) ≤ δ := by
    apply hs
    rintro i z ⟨⟨x, hx, hxz⟩, y, hy, hyz⟩
    exact ⟨x, ⟨y, RelA.core_of_block i ⟨_, hxz, hyz⟩ hx hy⟩, hxz⟩
  refine of_sub R (RelA.core_blockwise _ _ _) (RelA.core_le ..) (le_trans ?_ h)
  unfold defect
  have he : ℓ L.obj - ℓ.sb R.dom ≤ L.pack.defect ℓ + δ := by
    rw [L.pack.defect_eq]
    have hm : ℓ.sb L.pack.mulVal ≤ ℓ X - L.pack.rank ℓ := by
      unfold RelA.rank; linarith [ℓ.sb_le L.pack.range]

    linarith [L.pack.len_push_le ℓ R.dom, L.pack.rank_le_tgt ℓ]
  linarith [L'.pack.defect_nonneg ℓ]

end Layout
end OAI.NumberTheory.Langlands
