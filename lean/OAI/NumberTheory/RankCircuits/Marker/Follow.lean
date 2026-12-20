module
public import OAI.NumberTheory.RankCircuits.Marker.Realizes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

open MatTrop

/-- Canonical move for a marker matrix. -/
@[internal] def follow (a : HGL Marker ℝ) : Move :=
  move (framePerm a) (frameU a) ★(fun _ => 0)

section
variable (a : HGL Marker ℝ)

theorem physical_follow (b : Tile) :
    physical (follow a) b =
      wide (frame (framePerm a b) * hzg (frameU a b) * (frame b)⁻¹) := by
  have d : moveDelta (follow a) b = 0 := by standardize; rfl
  rw [physical_blocks,bent,bleed,d,follow,moveBend_move,moveTile_move,wide]
  congr 1
  rw [show hzm (0 : HMatrix Marker Bit ℤ) = 0 by apply HMatrix.ext; simp]
  standardize; simp

variable {a}

theorem mostTiles_frameGood (det : |hdet (hm a)| = 1) :
    MostTiles fun b => b ∈ frameGood a := by
  have h := badRatio_bound _ (frame_volume det)
  exact ⟨frameGood a, by trop [badRatio_nonneg (frameGood a)], fun _ t => t⟩

theorem frameU_mild (det : |hdet (hm a)| = 1) (mild : Mild gS a) (b : Tile) :
    Mild gS (hzg (frameU a b)) := by
  have h := frameU_bounds det b
  rw [hzg_inv] at h
  trop

theorem realizes_follow (det : |hdet (hm a)| = 1) (mild : Mild gS a) :
    Realizes (follow a) (wide a) where
  mild := wide_mild mild
  tiles b := by
    rw [physical_follow]
    exact wide_mild (((frame_mild _).mul (frameU_mild det mild b)).mul (frame_mild _).inv)
  near := (mostTiles_frameGood det).mono fun b hb => by
    rw [physical_follow]
    have c : HardNear gS (a * frame b) (frame (framePerm a b) * hzg (frameU a b)) := by
      trop [(frameClose det hb).1.1]
    have near := c.symm.mul (HardNear.refl _) (frame_mild b).inv (mild.mul (frame_mild b))
    rw [mul_inv_cancel_right] at near
    exact blockGL_near (by trop) near (by rw [sub_self]; trop) (HardNear.refl 1)
end

/-- Bit shear. -/
@[internal] def bitShear (d : HMatrix Marker Bit ℝ) : HGL Col ℝ :=
  blockGL 1 d 1

theorem bitShear_mild {d : HMatrix Marker Bit ℝ} (h : gS.Mod (hfrob d)) :
    Mild gS (bitShear d) :=
  blockGL_mild (by trop) (mild_one (by trop)) h (mild_one (by trop))

theorem bitShear_inv (d : HMatrix Marker Bit ℝ) :
    (bitShear d)⁻¹ = bitShear (-d) := by
  rw [bitShear,blockGL_inv,bitShear]
  simp only [inv_one,hm_one]
  congr 2
  standardize; simp

variable (d : HMatrix Marker Bit ℝ)

@[internal] def paintWish (b : Tile) : HMatrix Marker Bit ℝ :=
  hm (frame b)⁻¹ * d * hm bitPlumb

/-- Bit shear move, by integer rounding on the bit block. -/
@[internal] def splash : Move :=
  -- write paintWish in shadow
  move 1 ★(fun _ => 1)
    ★[f := frame, l := hm bitPlumb](fun b => (((f b)⁻¹).val * d * l).map (fun x => ⌊x⌋))

theorem splash_round (b : Tile) :
    gS.Mod (hfrob (hzm (moveDelta (splash d) b) - paintWish d b)) := by
  refine hfrob_mod (by trop) (by trop) fun i j => ?_
  rw [HMatrix.sub_apply,hzm_apply]
  have : 0 ≤ paintWish d b i j - moveDelta (splash d) b i j ∧
      paintWish d b i j - moveDelta (splash d) b i j ≤ 1 := by
    standardize
    exact ⟨sub_nonneg.mpr (Int.floor_le _), (Int.fract_lt_one _).le⟩
  trop

private theorem unpaint (f : HGL Marker ℝ) (l : HGL Bit ℝ) (x : HMatrix Marker Bit ℝ) :
    hm f * x * hm l⁻¹ - d = hm f * (x - hm f⁻¹ * d * hm l) * hm l⁻¹ := by
  standardize
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc f.val,
    ← Matrix.mul_assoc f.val,Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc d, Units.mul_inv, Matrix.mul_one]

theorem splash_bleed (b : Tile) :
    gS.Tiny (hfrob (bleed (splash d) b - d)) := by
  have t : moveTile (splash d) b = b := by simp [splash]
  rw [bleed,t,unpaint, ← paintWish]
  trop [splash_round d b,frame_mild b,bitPlumb_inv_tiny]

theorem physical_splash (b : Tile) :
    physical (splash d) b = bitShear (bleed (splash d) b) := by
  have bend : moveBend (splash d) b = 1 := by standardize; rfl
  have cast : hzg (1 : HGL Marker ℤ) = 1 := by standardize; simp
  have tile : moveTile (splash d) b = b := by simp [splash]
  rw [physical_blocks,bent,bend,cast,tile,mul_one,mul_inv_cancel,bitShear]

theorem realizes_splash (h : gS.Mod (hfrob d)) :
    Realizes (splash d) (bitShear d) where
  mild := bitShear_mild h
  tiles b := by
    rw [physical_splash]
    apply bitShear_mild
    rw [← sub_add_cancel (bleed _ _) d]
    trop [splash_bleed d b]
  near := MostTiles.all fun b => by
    rw [physical_splash]
    exact blockGL_near (by trop) (HardNear.refl _) (splash_bleed d b) (HardNear.refl _)

end OAI.NumberTheory.RankCircuits.Igneous
