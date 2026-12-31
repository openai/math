module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteRename
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star

/-!
# Palette operations, connectedness for travel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {Leg I J : Type} {c : ClockData Leg} {u : UFrame I} {v : UFrame J}

namespace Palette

theorem le_iff (x y : Palette c u) : x ≤ y ↔ Ramp.LE u.f x.toRamp y.toRamp :=
  Iff.rfl

@[simp] theorem canvas_shape (x : Palette c u) : Travel.shape x = x.shape := rfl

theorem ramp_le {x y : Palette c u} (h : x ≤ y) : Ramp.LE u.f x.toRamp y.toRamp := h

theorem shape_mono : Monotone (Travel.shape (P := Palette c u)) :=
  fun _ _ h => (ramp_le h).sub

theorem reindex_mono {f : J → I} (hf : Tendsto f v.f u.f) :
    Monotone (fun x : Palette c u => x.reindex v f) :=
  fun _ _ h => (ramp_le h).reindex hf

theorem shift_mono (r) : Monotone (fun x : Palette c u => x.shift r) :=
  fun _ _ h => (ramp_le h).shift r

end Palette

namespace Ramp

variable {l : Filter I} {x y z : Ramp c I} {a : Col} {P : (I → c.Color) → Prop}

@[simp] theorem patch_shape : (x.patch y).shape = x.shape ∪ y.shape := rfl

@[simp] theorem patch_colors (i a) : (x.patch y).colors i a =
    if a ∈ x.shape then x.colors i a else y.colors i a := rfl

theorem patch_col (a) : (x.patch y).col a =
    if a ∈ x.shape then x.col a else y.col a := by
  funext i
  rw [col_apply, patch_colors]
  split <;> rfl

@[simp] theorem patch_reindex (f : J → I) :
    (x.patch y).reindex f = (x.reindex f).patch (y.reindex f) :=
  rfl

@[simp] theorem patch_shift (r) : (x.patch y).shift r = (x.shift r).patch (y.shift r) := by
  refine Ramp.ext rfl ?_
  funext i a
  rw [shift_colors, patch_colors, patch_colors, shift_shape]
  split <;> rfl

theorem le_patch : LE l x (x.patch y) :=
  ⟨Finset.subset_union_left, .of_forall fun _ _ ha => (ite_eq_left ha).symm⟩

theorem le_patch_right (h : Disjoint x.shape y.shape) : LE l y (x.patch y) :=
  ⟨Finset.subset_union_right, .of_forall fun _ _ ha =>
    (ite_eq_right (Finset.disjoint_right.mp h ha)).symm⟩

theorem patch_le (hx : LE l x z) (hy : LE l y z) : LE l (x.patch y) z := by
  refine ⟨Finset.union_subset hx.sub hy.sub, ?_⟩
  filter_upwards [hx.eq, hy.eq] with i hi hj a ha
  rw [patch_colors]
  split
  · exact hi _ ‹_›
  · exact hj _ ((Finset.mem_union.mp ha).resolve_left ‹_›)

theorem LE.patch (h : LE l x y) : LE l (z.patch x) (z.patch y) := by
  refine ⟨Finset.union_subset_union le_rfl h.sub, ?_⟩
  filter_upwards [h.eq] with i hi a ha
  rw [patch_colors, patch_colors]
  split
  · exact rfl
  · exact hi _ ((Finset.mem_union.mp ha).resolve_left ‹_›)

theorem All.patch (hx : x.All P) (hy : y.All P) : (x.patch y).All P := by
  intro a ha
  rw [patch_col]
  split
  · exact hx _ ‹_›
  · exact hy _ ((Finset.mem_union.mp ha).resolve_left ‹_›)

end Ramp

variable [Fintype Leg] {slot : ℕ} {P Q : (I → c.Color) → Prop}

namespace ClockData.Star

variable (s : c.Star) (slot : ℕ) (t : I → c.Color)

@[simp] theorem ramp_shape : (s.ramp slot t).shape = s.face slot := rfl

@[simp] theorem ramp_colors (i a) : (s.ramp slot t).colors i a = s.nameColor (t i) a.2 := rfl

@[simp] theorem ramp_col (k) :
    (s.ramp slot t).col (slot, s.name k) = (fun i => s.color (t i) k) :=
  funext fun _ => s.nameColor_name ..

@[simp] theorem ramp_hub : (s.ramp slot t).col (slot, s.hub) = t :=
  funext fun _ => s.nameColor_hub ..

@[simp] theorem ramp_reindex (f : J → I) :
    (s.ramp slot t).reindex f = s.ramp slot (t ∘ f) := rfl

@[simp] theorem ramp_shift (r) :
    (s.ramp slot t).shift r = s.ramp slot (fun i => c.shift (r i) (t i)) := by
  refine Ramp.ext rfl ?_
  funext i a
  exact (s.nameColor_shift ..).symm

theorem ramp_le {l : Filter I} {t t' : I → c.Color} (h : t =ᶠ[l] t') :
    Ramp.LE l (s.ramp slot t) (s.ramp slot t') := by
  refine ⟨le_rfl, ?_⟩
  filter_upwards [h] with i hi a _
  rw [ramp_colors, ramp_colors, hi]

theorem ramp_all_iff : (s.ramp slot t).All P ↔ ∀ k, P (fun i => s.color (t i) k) := by
  constructor
  · intro h k
    rw [← s.ramp_col slot]
    exact h _ (s.name_mem_face ..)
  · intro h a _
    exact h (s.idx a.2)

theorem ramp_stars : (s.ramp slot t).Stars u slot := ⟨s, t, .refl⟩

theorem ramp_pal (h : ∀ k, P (fun i => s.color (t i) k)) : (s.ramp slot t).Pal u slot P :=
  ⟨s.slots_face slot, s.ramp_stars .., (s.ramp_all_iff ..).mpr h⟩

end ClockData.Star

namespace Ramp

variable {x y : Ramp c I}

theorem Stars.nonempty (h : x.Stars u slot) : x.shape.Nonempty := by
  obtain ⟨s, t, h⟩ := h
  exact (s.face_nonempty slot).mono h.sub

theorem Stars.mono (h : x.Stars u slot) (le : LE u.f x y) : y.Stars u slot := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t, h.trans le⟩

theorem Stars.reindex {f : J → I} (h : x.Stars u slot) (hf : Tendsto f v.f u.f) :
    (x.reindex f).Stars v slot := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t ∘ f, h.reindex hf⟩

theorem Stars.shift (h : x.Stars u slot) (r) : (x.shift r).Stars u slot := by
  obtain ⟨s, t, h⟩ := h
  have he := h.shift r
  rw [s.ramp_shift] at he
  exact ⟨s, _, he⟩

namespace Pal

theorem nonempty (h : x.Pal u slot P) : x.shape.Nonempty := h.stars.nonempty

theorem mono (h : x.Pal u slot P) (hp : ∀ ⦃t⦄, P t → Q t) : x.Pal u slot Q :=
  ⟨h.slots, h.stars, fun _ ha => hp (h.all _ ha)⟩

theorem patch (hx : x.Pal u slot P) (hy : y.Pal u slot P) : (x.patch y).Pal u slot P := by
  refine ⟨?_, hx.stars.mono le_patch, hx.all.patch hy.all⟩
  rw [patch_shape, Face.slots, Finset.image_union, ← Face.slots, ← Face.slots,
    hx.slots, hy.slots, Finset.union_idempotent]

theorem reindex {f : J → I} {Q : (J → c.Color) → Prop} (h : x.Pal u slot P)
    (hf : Tendsto f v.f u.f) (hp : ∀ ⦃t⦄, P t → Q (t ∘ f)) : (x.reindex f).Pal v slot Q :=
  ⟨h.slots, h.stars.reindex hf, fun _ ha => hp (h.all _ ha)⟩

theorem shift {r : I → Leg → ℝ} (h : x.Pal u slot P)
    (hp : ∀ ⦃t⦄, P t → Q (fun i => c.shift (r i) (t i))) : (x.shift r).Pal u slot Q :=
  ⟨h.slots, h.stars.shift r, fun _ ha => hp (h.all _ ha)⟩

theorem reindex_shift {f : J → I} {r : J → Leg → ℝ}
    {Q : (J → c.Color) → Prop} (h : x.Pal u slot P) (hf : Tendsto f v.f u.f)
    (hp : ∀ ⦃t⦄, P t → Q (fun i => c.shift (r i) (t (f i)))) :
    ((x.reindex f).shift r).Pal v slot Q :=
  ⟨h.slots, (h.stars.reindex hf).shift r, fun _ ha => hp (h.all _ ha)⟩

theorem sub (hy : y.Pal u slot P) (le : LE u.f x y) (hx : x.Stars u slot)
    (hp : ∀ ⦃t t'⦄, P t → t =ᶠ[u.f] t' → P t') : x.Pal u slot P := by
  refine ⟨?_, hx, hy.all.mono le hp⟩
  have hn := hx.nonempty.image Prod.fst
  have hl : x.shape.slots ⊆ {slot} := by
    rw [← hy.slots]
    exact Finset.image_subset_image le.sub
  exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hn,
    fun _ ha => Finset.mem_singleton.mp (hl ha)⟩

end Pal

end Ramp

namespace Palette

/-- Joinedness axiom of a realm traveling in one slot. -/
theorem joined {N : Type*} {R : Travel.Realm u (Palette c u) N}
    (h : ∀ {x}, R.pal x ↔ x.Pal slot P) : R.Joined := by
  intro S hne hs
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hd⟩ := x.toRamp.rename_disjoint (S.biUnion Travel.shape)
  let a := x.rename n
  have ha := (h.mp (hs x hx)).rename n
  refine ⟨a, a.patch, h.mpr ha, ?_, ?_⟩
  · intro y hy
    have hd' : Disjoint a.shape y.shape :=
      hd.mono_right (Finset.subset_biUnion_of_mem Travel.shape hy)
    exact ⟨h.mpr (ha.patch (h.mp (hs y hy))), Ramp.le_patch_right hd', Ramp.le_patch⟩
  · intro y _ z _ hz
    exact (ramp_le hz).patch

end Palette

end OAI.NumberTheory.Langlands.LatticeModifications
