module

public import OAI.NumberTheory.Langlands.BlockView
public import OAI.NumberTheory.Langlands.LMS.SceneBridge.ScenePack
public import OAI.NumberTheory.Langlands.Arrows.Scene.Hom
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
import OAI.NumberTheory.Langlands.LMSStable

/-!
# Cylinders on LMS scenes

Tensor on points of row blocks, extending by zero when a factor is
categorically zero. The compatibility criterion `arr_tensor` leads
to morphisms of scenes for the two cylinders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Arrows.Scene
variable {C : Ac.{0}} (S : Scene C) {X : C}

theorem eq_of_isZero (h : IsZeroA X) (x y : S.P X) : x = y :=
  (S.arrow.subsingleton_of_isZero h).elim x y

theorem rk_of_isZero (h : IsZeroA X) (x : S.P X) : rk x = 0 := by
  rw [S.eq_of_isZero h x 0, S.rk_zero]

theorem mass_of_isZero (h : IsZeroA X) : BT.mass (S.P X) = 0 := by
  simpa [S.rk_zero] using (rk_shift (0 : S.P X) 1).symm.trans (S.rk_of_isZero h _)

end Arrows.Scene

variable {C : Ac.{0}} [Tensor C] [Rows C]

namespace Rows
variable {g h : Grade C} {X : block g} {Y : block h} {A : Row C}

abbrev Frame (X : block g) (A : Row C) := (blockView g).Frame X A

theorem frame (hx : ¬ IsZeroA X) : ∃ A, Nonempty (Frame X A) :=
  (blockView g).exists_frame hx

open Classical in
def blockDim (X : block g) : ℝ :=
  if hx : ¬ IsZeroA X then (frame hx).choose.dim else 0

theorem blockDim_frame (i : Frame X A) : blockDim X = A.dim := by
  rw [blockDim, dite_eq_left i.not_isZero]
  exact (Classical.choice (frame i.not_isZero).choose_spec).dim_eq i

theorem blockDim_zero (hx : IsZeroA X) : blockDim X = 0 := by
  rw [blockDim, dite_eq_right (not_not.mpr hx)]

theorem blockDim_nonneg (X : block g) : 0 ≤ blockDim X := by
  unfold blockDim
  split
  · exact (Row.dim_pos _).le
  · exact le_rfl

theorem isZero_tensor_left (hx : IsZeroA X) : IsZeroA (blockTensor g h X Y) :=
  ((blockTensor g h).right Y).map_isZero hx

theorem isZero_tensor_right (hy : IsZeroA Y) : IsZeroA (blockTensor g h X Y) :=
  ((blockTensor g h).left X).map_isZero hy

theorem zero_or_frames (X : block g) (Y : block h) :
    IsZeroA (blockTensor g h X Y) ∨
      ∃ A B, Nonempty (Frame X A) ∧ Nonempty (Frame Y B) := by
  refine or_iff_not_imp_left.mpr (fun hn => ?_)
  obtain ⟨A, i⟩ := frame (mt isZero_tensor_left hn)
  obtain ⟨B, j⟩ := frame (mt isZero_tensor_right hn)
  exact ⟨A, B, i, j⟩

end Rows

namespace LMS
open Arrows Rows

/-- Bridges to a scene per row block. -/
structure Blocks (S : LMS C) where
  scene (g : Grade C) : Scene (block g)
  bridge {g} : S.SceneBridge (blockView g) (scene g)

namespace Blocks
variable {S : LMS C} (M : S.Blocks)
variable {g h : Grade C} {X X' : block g} {Y Y' : block h}
variable {A A' B B' : Row C}

theorem mass (X : block g) : BT.mass ((M.scene g).P X) = blockDim X := by
  by_cases hx : IsZeroA X
  · rw [(M.scene g).mass_of_isZero hx, blockDim_zero hx]
  · obtain ⟨A, ⟨i⟩⟩ := frame hx
    rw [M.bridge.mass i, blockDim_frame i]

/-- Tensor point. -/
def tensor (p : (M.scene g).P X) (q : (M.scene h).P Y) :
    (M.scene (g * h)).P (blockTensor g h X Y) :=
  Classical.epsilon (fun z => ∃ A B, ∃ i : Frame X A, ∃ j : Frame Y B, ∃ x y,
    M.bridge.pack i x = p ∧ M.bridge.pack j y = q ∧ M.bridge.pack (i.tensor j) (S.mul x y) = z)

private theorem arr_mul
    {i : Frame X A} {i' : Frame X' A'} {j : Frame Y B} {j' : Frame Y' B'}
    {x x' y y'} {f : Mor X X'} {k : Mor Y Y'}
    (hf : (M.scene g).arrow.arr (M.bridge.pack i x) f (M.bridge.pack i' x'))
    (hk : (M.scene h).arrow.arr (M.bridge.pack j y) k (M.bridge.pack j' y')) :
    (M.scene (g * h)).arrow.arr
      (M.bridge.pack (i.tensor j) (S.mul x y))
      ((blockTensor g h).map f k)
      (M.bridge.pack (i'.tensor j') (S.mul x' y')) := by
  rw [SceneBridge.arr_iff, View.Frame.map_tensor]
  rw [SceneBridge.arr_iff] at hf hk
  exact hf.tensor hk

theorem tensor_pack (i : Frame X A) (j : Frame Y B) (x y) :
    M.tensor (M.bridge.pack i x) (M.bridge.pack j y) = M.bridge.pack (i.tensor j) (S.mul x y) := by
  let P (z) := ∃ A' B', ∃ i' : Frame X A', ∃ j' : Frame Y B', ∃ x' y',
    M.bridge.pack i' x' = M.bridge.pack i x ∧ M.bridge.pack j' y' = M.bridge.pack j y ∧
      M.bridge.pack (i'.tensor j') (S.mul x' y') = z
  obtain ⟨A', B', i', j', x', y', hx, hy, e⟩ :
      P (M.tensor (M.bridge.pack i x) (M.bridge.pack j y)) :=
    Classical.epsilon_spec (p := P) ⟨_, _, _, i, j, x, y, rfl, rfl, rfl⟩
  rw [← e, le_antisymm_iff, ← (M.scene (g * h)).arrow.arr_id,
    ← (M.scene (g * h)).arrow.arr_id, ← BiAF.map_aid]
  exact ⟨M.arr_mul ((M.scene g).arrow.arr_id.mpr hx.le) ((M.scene h).arrow.arr_id.mpr hy.le),
    M.arr_mul ((M.scene g).arrow.arr_id.mpr hx.ge) ((M.scene h).arrow.arr_id.mpr hy.ge)⟩

variable {p : (M.scene g).P X} {p' : (M.scene g).P X'}
  {q : (M.scene h).P Y} {q' : (M.scene h).P Y'}

theorem arr_tensor {f : Mor X X'} {k : Mor Y Y'}
    (hf : (M.scene g).arrow.arr p f p') (hk : (M.scene h).arrow.arr q k q') :
    (M.scene (g * h)).arrow.arr (M.tensor p q) ((blockTensor g h).map f k) (M.tensor p' q') := by
  rcases zero_or_frames X Y with hz|⟨A, B, ⟨i⟩, ⟨j⟩⟩
  · rw [hz.eq_from ((blockTensor g h).map f k)]; exact ArrowSys.arr_zero ..
  rcases zero_or_frames X' Y' with hz|⟨A', B', ⟨i'⟩, ⟨j'⟩⟩
  · rw [hz.eq_to ((blockTensor g h).map f k)]; exact ArrowSys.arr_zero ..
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective p
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective q
  obtain ⟨x', rfl⟩ := (M.bridge.pack i').surjective p'
  obtain ⟨y', rfl⟩ := (M.bridge.pack j').surjective q'
  rw [tensor_pack, tensor_pack]
  exact M.arr_mul hf hk

variable (p q)

theorem rk_tensor :
    rk (M.tensor p q) = blockDim Y * rk p + blockDim X * rk q := by
  by_cases hx : IsZeroA X
  · rw [Scene.rk_of_isZero _ (isZero_tensor_left hx), Scene.rk_of_isZero _ hx,
      blockDim_zero hx, zero_mul, mul_zero, add_zero]
  by_cases hy : IsZeroA Y
  · rw [Scene.rk_of_isZero _ (isZero_tensor_right hy), Scene.rk_of_isZero _ hy,
      blockDim_zero hy, zero_mul, mul_zero, add_zero]
  obtain ⟨A, ⟨i⟩⟩ := frame hx
  obtain ⟨B, ⟨j⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective p
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective q
  rw [tensor_pack, SceneBridge.rk_pack, Row.dim_mul, S.rk_mul,
    SceneBridge.rk_pack, SceneBridge.rk_pack, blockDim_frame i, blockDim_frame j]
  ring

theorem tensor_zero_zero (X : block g) (Y : block h) :
    M.tensor (X := X) (Y := Y) 0 0 = 0 := by
  rcases zero_or_frames X Y with hz|⟨A, B, ⟨i⟩, ⟨j⟩⟩
  · exact Scene.eq_of_isZero _ hz ..
  rw [← M.bridge.pack_zero i, ← M.bridge.pack_zero j, tensor_pack, S.mul_zero_zero,
    SceneBridge.pack_zero]

theorem tensor_shift (s t : ℝ) :
    M.tensor (shift p s) (shift q t) = shift (M.tensor p q) (s + t) := by
  rcases zero_or_frames X Y with hz|⟨A, B, ⟨i⟩, ⟨j⟩⟩
  · exact Scene.eq_of_isZero _ hz ..
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective p
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective q
  rw [← SceneBridge.pack_shift, ← SceneBridge.pack_shift, tensor_pack, tensor_pack,
    S.shift_mul_shift, SceneBridge.pack_shift]

theorem tensor_inf_left (r : (M.scene g).P X) :
    M.tensor (p ⊓ r) q = M.tensor p q ⊓ M.tensor r q := by
  rcases zero_or_frames X Y with hz|⟨A, B, ⟨i⟩, ⟨j⟩⟩
  · exact Scene.eq_of_isZero _ hz ..
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective p
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective q
  obtain ⟨z, rfl⟩ := (M.bridge.pack i).surjective r
  rw [← SceneBridge.pack_inf, tensor_pack, tensor_pack, tensor_pack, S.mul_inf_left,
    SceneBridge.pack_inf]

theorem tensor_inf_right (r : (M.scene h).P Y) :
    M.tensor p (q ⊓ r) = M.tensor p q ⊓ M.tensor p r := by
  rcases zero_or_frames X Y with hz|⟨A, B, ⟨i⟩, ⟨j⟩⟩
  · exact Scene.eq_of_isZero _ hz ..
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective p
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective q
  obtain ⟨z, rfl⟩ := (M.bridge.pack j).surjective r
  rw [← SceneBridge.pack_inf, tensor_pack, tensor_pack, tensor_pack, S.mul_inf_right,
    SceneBridge.pack_inf]

/-- Left cylinder (tensor a point in the left factor with zero in `Y`). -/
def left (g) (Y : block h) :
    (M.scene g).Hom (M.scene (g * h)) ((blockTensor g h).right Y) (blockDim Y) where
  app x := M.tensor x 0
  nonneg := blockDim_nonneg _
  map_arr hf := M.arr_tensor hf ((M.scene h).origin _)
  map_zero X := M.tensor_zero_zero X Y
  map_shift x t := by simpa using M.tensor_shift (Y := Y) x 0 t 0
  map_inf _ _ := M.tensor_inf_left ..
  rk_map x := by rw [M.rk_tensor, Scene.rk_zero, mul_zero, add_zero]

/-- Right cylinder. -/
def right (X : block g) (h) :
    (M.scene h).Hom (M.scene (g * h)) ((blockTensor g h).left X) (blockDim X) where
  app y := M.tensor 0 y
  nonneg := blockDim_nonneg _
  map_arr hf := M.arr_tensor ((M.scene g).origin _) hf
  map_zero Y := M.tensor_zero_zero X Y
  map_shift y t := by simpa using M.tensor_shift (X := X) 0 y 0 t
  map_inf _ _ := M.tensor_inf_right ..
  rk_map y := by rw [M.rk_tensor, Scene.rk_zero, mul_zero, zero_add]

end Blocks
end LMS
end OAI.NumberTheory.Langlands
