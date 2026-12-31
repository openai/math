module

public import OAI.NumberTheory.Langlands.RelA.Distance
public import OAI.NumberTheory.Langlands.SplitFinite
import Mathlib.Tactic.Linarith

/-!
# Basic alignment calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Layout

section simp

@[simp] theorem obj_map (L : Layout X ι) (f : ι → κ) : (L.map f).obj = L.obj := rfl

@[simp] theorem split_map (L : Layout X ι) (f : ι → κ) : (L.map f).split = L.split.map f := rfl

@[simp] theorem pack_map (L : Layout X ι) (f : ι → κ) : (L.map f).pack = L.pack := rfl

@[simp] theorem obj_post (L : Layout X ι) (R : RelA X Y) : (L.post R).obj = L.obj := rfl

@[simp] theorem split_post (L : Layout X ι) (R : RelA X Y) : (L.post R).split = L.split := rfl

@[simp] theorem pack_post (L : Layout X ι) (R : RelA X Y) :
    (L.post R).pack = L.pack ≫ᵣ R := rfl

@[simp] theorem obj_layout (S : Split X ι) : S.layout.obj = X := rfl
@[simp] theorem split_layout (S : Split X ι) : S.layout.split = S := rfl
@[simp] theorem pack_layout (S : Split X ι) : S.layout.pack = RelA.refl X := rfl

end simp

variable (ℓ : Length C ℝ)

theorem defect_nonneg (L : Layout X ι) : 0 ≤ L.defect ℓ := L.pack.defect_nonneg ℓ

@[simp] theorem defect_map (L : Layout X ι) (f : ι → κ) :
    (L.map f).defect ℓ = L.defect ℓ := rfl

theorem defect_post (L : Layout X ι) (R : RelA X Y) :
    (L.post R).defect ℓ ≤ L.defect ℓ + R.defect ℓ :=
  L.pack.defect_seq ..

@[simp] theorem defect_layout (S : Split X ι) : S.layout.defect ℓ = 0 :=
  RelA.defect_refl ℓ

theorem aligns_refl (L : Layout X ι) : L.Aligns ℓ L 0 :=
  ⟨.refl _, RelA.blockwise_refl _, by simp⟩

variable {ℓ} {L L' L'' : Layout X ι} {ε ε' : ℝ}

namespace Aligns

theorem mono (h : L.Aligns ℓ L' ε) (he : ε ≤ ε') : L.Aligns ℓ L' ε' := by
  obtain ⟨R, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨R, h₁, h₂.trans he, h₃.trans he, h₄.trans he⟩

theorem nonneg (h : L.Aligns ℓ L' ε) : 0 ≤ ε := by
  obtain ⟨R, -, h, -⟩ := h
  exact (R.defect_nonneg ℓ).trans h

theorem refl (he : 0 ≤ ε) : L.Aligns ℓ L ε := (aligns_refl ..).mono he

theorem symm (h : L.Aligns ℓ L' ε) : L'.Aligns ℓ L ε := by
  obtain ⟨R, hb, hd, h₁, h₂⟩ := h
  exact ⟨R.flip, hb.flip, by simpa, h₂, h₁⟩

theorem trans (h : L.Aligns ℓ L' ε) (h' : L'.Aligns ℓ L'' ε') :
    L.Aligns ℓ L'' (ε + ε') := by
  obtain ⟨R, hb, hd, h₁, h₂⟩ := h
  obtain ⟨R', hb', hd', h₁', h₂'⟩ := h'
  refine ⟨R ≫ᵣ R', hb.seq hb', (R.defect_seq ..).trans (add_le_add hd hd'), ?_, ?_⟩
  · rw [RelA.seq_assoc]
    exact (RelA.dist₁_triangle _ _ (R ≫ᵣ L'.pack) _).trans
      (add_le_add h₁ ((R.dist₁_seq_right ..).trans h₁'))
  · rw [RelA.flip_seq, RelA.seq_assoc, add_comm]
    exact (RelA.dist₁_triangle _ _ (R'.flip ≫ᵣ L'.pack) _).trans
      (add_le_add h₂' ((R'.flip.dist₁_seq_right ..).trans h₂))

theorem map (h : L.Aligns ℓ L' ε) (f : ι → κ) :
    (L.map f).Aligns ℓ (L'.map f) ε := by
  obtain ⟨R, hb, h'⟩ := h
  exact ⟨R, hb.map f, h'⟩

theorem post (h : L.Aligns ℓ L' ε) (S : RelA X Y) :
    (L.post S).Aligns ℓ (L'.post S) ε := by
  obtain ⟨R, hb, hd, h₁, h₂⟩ := h
  refine ⟨R, hb, hd, ?_, ?_⟩
  · simpa only [obj_post, pack_post, RelA.seq_assoc] using
      (L.pack.dist₁_seq_left ℓ (R ≫ᵣ L'.pack) S).trans h₁
  · simpa only [obj_post, pack_post, RelA.seq_assoc] using
      (L'.pack.dist₁_seq_left ℓ (R.flip ≫ᵣ L.pack) S).trans h₂

theorem defect_le (h : L.Aligns ℓ L' ε) :
    L.defect ℓ ≤ L'.defect ℓ + 3 * ε := by
  obtain ⟨R, -, hd, h₁, -⟩ := h
  unfold defect
  linarith [L.pack.defect_le ℓ (R ≫ᵣ L'.pack), R.defect_seq ℓ L'.pack]

theorem of_rel (R : RelA L.obj L'.obj) (hb : R.Blockwise L.split L'.split)
    (h : R.defect ℓ + L.pack.dist₁ ℓ (R ≫ᵣ L'.pack) ≤ ε) :
    L.Aligns ℓ L' ε :=
  ⟨R, hb, (le_add_of_nonneg_right (RelA.dist₁_nonneg ..)).trans h,
    (le_add_of_nonneg_left (R.defect_nonneg ..)).trans h, (R.cancel_left ..).trans h⟩

theorem of_dist {R R' : RelA Y X} {S : Split Y ι}
    (h : R.dist₁ ℓ R' ≤ ε) :
    Aligns ℓ ⟨Y, S, R⟩ ⟨Y, S, R'⟩ ε :=
  of_rel (.refl _) (RelA.blockwise_refl S) (by simpa)

theorem of_post_dist (L : Layout X ι) {R R' : RelA X Y}
    (h : R.dist₁ ℓ R' ≤ ε) :
    (L.post R).Aligns ℓ (L.post R') ε :=
  of_dist ((L.pack.dist₁_seq_right ..).trans h)

theorem post_dist (h : L.Aligns ℓ L' ε) {R R' : RelA X Y} (hd : R.dist₁ ℓ R' ≤ ε') :
    (L.post R).Aligns ℓ (L'.post R') (ε + ε') :=
  (h.post R).trans (of_post_dist _ hd)

theorem of_close (R : RelA L.obj L'.obj) (hb : R.Blockwise L.split L'.split)
    (hd : R.defect ℓ ≤ ε)
    (h : R.dist₁ ℓ (L.pack ≫ᵣ L'.pack.flip) + max (L.defect ℓ) (L'.defect ℓ) ≤ ε) :
    L.Aligns ℓ L' ε := by
  refine ⟨R, hb, hd, le_trans ?_ h, le_trans ?_ h⟩
  · have hm := L.pack.cancel_right ℓ L'.pack.flip R
    rw [RelA.flip_flip, RelA.defect_flip, add_comm] at hm
    exact hm.trans (add_le_add le_rfl (le_max_right _ _))
  · have hm := L'.pack.cancel_right ℓ L.pack.flip R.flip
    rw [RelA.flip_flip, RelA.defect_flip, add_comm] at hm
    rw [← RelA.dist₁_flip ℓ R, RelA.flip_seq, RelA.flip_flip]
    exact hm.trans (add_le_add le_rfl (le_max_left _ _))

/-- It suffices to have a blockwise subrelation connecting compatible packets;
cost controlled just by codimension of domain besides the layout defects. -/
theorem of_sub (R : RelA L.obj L'.obj) (hb : R.Blockwise L.split L'.split)
    (hs : R ≤ L.pack ≫ᵣ L'.pack.flip)
    (h : 2 * (L.defect ℓ + L'.defect ℓ + (ℓ L.obj - ℓ.sb R.dom)) ≤ ε) :
    L.Aligns ℓ L' ε := by
  have h₁ := L.pack.defect_seq ℓ L'.pack.flip
  rw [RelA.defect_flip] at h₁
  have h₂ := L.pack.defect_nonneg ℓ
  have h₃ := L'.pack.defect_nonneg ℓ
  unfold defect at h
  refine of_close R hb ((RelA.defect_le_of_le ℓ hs).trans (by linarith)) ?_
  have hm : max (L.defect ℓ) (L'.defect ℓ) ≤ L.pack.defect ℓ + L'.pack.defect ℓ :=
    max_le (le_add_of_nonneg_right h₃) (le_add_of_nonneg_left h₂)
  linarith [RelA.dist₁_le_of_le ℓ hs, ℓ.sb_le R.dom]

/-- Blockwise element criterion. The two layouts can jointly represent
all block elements on the first side (possibly after restricting those blocks). -/
theorem of_forall_block [Finite ι] (A : Sb L.obj) (ha : L.split.Stable A)
    (hex : ∀ i, ∀ x ∈ A ⊓ L.split.block i,
      ∃ y ∈ L'.split.block i, ∃ z, L.pack x z ∧ L'.pack y z)
    (h : 2 * (L.defect ℓ + L'.defect ℓ + (ℓ L.obj - ℓ.sb A)) ≤ ε) :
    L.Aligns ℓ L' ε := by
  let R := (L.pack ≫ᵣ L'.pack.flip).core L.split L'.split
  have hs : A ≤ R.dom := by
    refine ha.le_of_block fun i x hx => ?_
    obtain ⟨y, hy, hr⟩ := hex i x hx
    exact ⟨y, RelA.core_of_block i hr hx.2 hy⟩
  refine of_sub R (RelA.core_blockwise _ _ _) (RelA.core_le ..) ?_
  linarith [ℓ.sb_mono hs]

theorem of_total [Finite ι]
    (hex : ∀ i, ∀ x ∈ L.split.block i,
      ∃ y ∈ L'.split.block i, ∃ z, L.pack x z ∧ L'.pack y z)
    (h : 2 * (L.defect ℓ + L'.defect ℓ) ≤ ε) :
    L.Aligns ℓ L' ε :=
  of_forall_block ⊤ L.split.stable_top (by simpa) (by simpa)

end Aligns

@[simp] theorem refines_id : L.Refines ℓ L' id ε ↔ L.Aligns ℓ L' ε := .rfl

namespace Refines

variable {M : Layout X κ} {μ : Type*} {N : Layout X μ} {f : ι → κ}

theorem aligns (h : L.Refines ℓ M f ε) : (L.map f).Aligns ℓ M ε := h

theorem mono (h : L.Refines ℓ M f ε) (he : ε ≤ ε') : L.Refines ℓ M f ε' := h.aligns.mono he

theorem refl (he : 0 ≤ ε) : L.Refines ℓ L id ε := Aligns.refl he

theorem trans {g : κ → μ} (h : L.Refines ℓ M f ε) (h' : M.Refines ℓ N g ε') :
    L.Refines ℓ N (g ∘ f) (ε + ε') :=
  (h.aligns.map g).trans h'.aligns

theorem map (h : L.Refines ℓ M f ε) (g : κ → μ) :
    L.Refines ℓ (M.map g) (g ∘ f) ε :=
  h.aligns.map g

theorem post (h : L.Refines ℓ M f ε) (R : RelA X Y) :
    (L.post R).Refines ℓ (M.post R) f ε :=
  h.aligns.post R

end Refines

end Layout
end OAI.NumberTheory.Langlands
