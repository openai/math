module

public import OAI.NumberTheory.ShaFiniteness.Direct.Ortho
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub

/-!
# Canonical projectors of direct blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

variable {C : Stage} {X Y : C.Obj}

/-- The quotient by a complement identifies with the subobject. -/
def Stage.Obj.Cut.along {U V : X.Cut} (h : IsCompl U V) : U.sub ≅ₒ V.quot :=
  ⟨V.proj.comp U.incl, by
    constructor
    · intro x y e
      apply U.incl_injective
      have hv : U.incl x - U.incl y ∈ V := (V.proj_eq_proj ..).mp e
      apply sub_eq_zero.mp
      rw [← Cut.mem_bot, ← h.inf_eq_bot]
      exact Cut.mem_inf.mpr ⟨U.sub_mem (U.incl_mem x) (U.incl_mem y),hv⟩
    · intro x
      obtain ⟨a,rfl⟩ := V.proj_surjective x
      have : a ∈ U ⊔ V := by rw [h.sup_eq_top]; simp
      obtain ⟨u,hu,v,hv,rfl⟩ := Cut.mem_sup.mp this
      refine ⟨⟨u,hu⟩,?_⟩
      rw [map_add, (V.proj_eq_zero v).mpr hv, add_zero]
      rfl⟩

namespace Blocks

variable [C.Full] {ι : Type*} [Fintype ι] (b : Blocks X.Cut ι)

lemma block_compl (i) : IsCompl (b.block i) (b.mask {i}ᶜ) := by
  rw [← b.mask_singleton i]
  apply IsCompl.of_eq
  · rw [← b.mask_inter]; simp
  · rw [← b.mask_union]; simp

def proj (i : ι) : X ⟶ₒ X :=
  (b.block i).incl.comp
    ((Cut.along (b.block_compl i)).symm.hom.comp (b.mask {i}ᶜ).proj)

lemma proj_mem (i x) : b.proj i x ∈ b.block i := (b.block i).incl_mem _

lemma proj_on {x i} (h : x ∈ b.block i) : b.proj i x = x :=
  congrArg (b.block i).incl ((Cut.along (b.block_compl i)).symm_apply_apply ⟨x,h⟩)

lemma proj_off {x i j} (h : x ∈ b.block i) (hne : i ≠ j) : b.proj j x = 0 := by
  have hm : x ∈ b.mask {j}ᶜ := b.block_le_mask (show i ∈ ({j} : Set ι)ᶜ from hne) h
  rw [proj, Hom.comp_apply, Hom.comp_apply, (Cut.proj_eq_zero _ _).mpr hm, map_zero, map_zero]

lemma range_proj (i) : (b.proj i).range = b.block i := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
    exact b.proj_mem i y
  · exact fun x hx => Hom.mem_range.mpr ⟨x,b.proj_on hx⟩

lemma ortho_proj : Ortho b.proj where
  sq i := Hom.ext fun _ => b.proj_on (b.proj_mem i _)
  mul h := Hom.ext fun _ => b.proj_off (b.proj_mem _ _) h.symm

lemma proj_mul_proj [DecidableEq ι] (i j) :
    b.proj i * b.proj j = if i = j then b.proj i else 0 := by
  split
  · subst j; exact b.ortho_proj.sq _
  · exact b.ortho_proj.mul ‹_›

lemma hom_ext {f g : X ⟶ₒ Y} (h : ∀ i, ∀ x ∈ b.block i, f x = g x) : f = g := by
  have k : ⊤ ≤ (f - g).ker := by
    rw [← b.cover]
    exact iSup_le fun i x hx => Hom.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact Hom.ext fun _ => sub_eq_zero.mp (Hom.mem_ker.mp (k (by simp)))

lemma sum_proj : ∑ i, b.proj i = 1 := by
  refine b.hom_ext fun i x hx => ?_
  rw [Hom.sum_apply, Fintype.sum_eq_single i, b.proj_on hx, Hom.one_apply]
  exact fun j h => b.proj_off hx h.symm

lemma blocks_proj : b.ortho_proj.blocks b.sum_proj = b :=
  Blocks.ext (funext b.range_proj)

lemma split_proj (U) : b.Split U ↔ ∀ i, (b.proj i).Stable U := by
  rw [← b.ortho_proj.blocks_split b.sum_proj, blocks_proj]

lemma commute_proj (τ : ι → ι) (hτ : Function.Injective τ) {f : X ⟶ₒ X}
    (h : ∀ i, f.map (b.block i) ≤ b.block (τ i)) (i) :
    f * b.proj i = b.proj (τ i) * f := by
  refine b.hom_ext fun j x hx => ?_
  have hy := h j (f.map_mem hx)
  rw [Hom.mul_apply, Hom.mul_apply]
  rcases eq_or_ne j i with rfl|hne
  · rw [b.proj_on hx, b.proj_on hy]
  · rw [b.proj_off hx hne, b.proj_off hy (hτ.ne hne), map_zero]

end Blocks
end OAI.NumberTheory.ShaFiniteness
