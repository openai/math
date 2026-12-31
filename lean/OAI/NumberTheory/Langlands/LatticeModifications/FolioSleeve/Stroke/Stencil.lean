module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Broom
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Texture
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Unscaled stroke measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Stroke

open Easel Finset Vacuum

lemma count (b : Stroke) : b.grains.card = b.p.g := by
  rw [grains,card_image_of_injective _ b.grain_inj,card_range]

def foot (b : Stroke) : ℝ := b.p.foot

def chip (b : Stroke) : ℝ := b.p.chip

def bite (b : Stroke) : ℝ := b.p.w * b.chip

def debit (b : Stroke) : ℝ := b.p.g * b.chip

variable {b : Stroke}

lemma paid_q (v : b.p.Valid) {x} (a : x ∈ b.paid) : x.q = b.p.head := by
  obtain ⟨_,_,k⟩ := mem_biUnion.mp a
  obtain ⟨_,_,rfl⟩ := mem_image.mp k
  exact Brush.plus_q v _

lemma grain_q (v : b.p.Valid) {Y} (g : Y ∈ b.grains) {x} (a : x ∈ Y) : (x.q : ℝ) = b.chip := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨_,_,k⟩ := mem_biUnion.mp a
  obtain ⟨_,_,rfl⟩ := mem_image.mp k
  rw [Brush.minus_q v]
  rfl

private lemma width_of (L : Face) (f : Col → Badges) (x : ℝ)
    (col : ∀ c, ∀ y ∈ f c, y.col = c)
    (pay : ∀ c, width (f c) c = x) :
    width (L.biUnion f) = ray L x := by
  funext c
  rw [width,Badges.width,sum_biUnion,Rat.cast_sum]
  · have val (d) : ((∑ y ∈ f d, y.width c : ℚ) : ℝ) = if d = c then x else 0 := by
      split
      · subst d; exact pay c
      · rename_i n
        apply Rat.cast_eq_zero.mpr
        exact sum_eq_zero fun y k => ite_eq_right (by rwa [col _ y k])
    simp [val,ray]
  · exact fun _ _ _ _ n => disjoint_left.mpr fun _ y z =>
      n ((col _ _ y).symm.trans (col _ _ z))

lemma paid_ray (v : b.p.Valid) : width b.paid = ray (band b.token) b.foot :=
  width_of _ _ _ (fun _ _ m => Brush.col_eq (Brush.paid_sub m))
    (fun c => congrArg _ (Brush.paid_width (b := b.atCol c) v))

lemma grain_ray (v : b.p.Valid) {Y} (g : Y ∈ b.grains) :
    width Y = ray (band b.token) b.bite := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp g
  refine width_of _ _ _ ?_ ?_
  · intro _ _ m; obtain ⟨_,_,rfl⟩ := mem_image.mp m; rfl
  · intro c
    have w : ((b.atCol c).grain i).width c = _ := Brush.grain_width (b := b.atCol c) v i
    rw [width,w,Rat.cast_mul,Rat.cast_natCast]
    rfl

lemma bite_pos (v : b.p.Valid) : 0 < b.bite :=
  mul_pos (by positivity) (Rat.cast_pos.mpr v.2)

end Stroke
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
