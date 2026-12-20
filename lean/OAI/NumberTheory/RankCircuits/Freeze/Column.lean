module

public import OAI.NumberTheory.RankCircuits.Freeze.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix MatTrop


/-- Integral column. Acts on column signals per tile; also acts by shifts
dually. -/
abbrev Pole := Tile ⟶ᵢ (Col ⟶ᵢ ℤˢ)

/-- Test direction in physical column coordinates. -/
abbrev Glow := Col ⟶ᵢ ℝˢ

/-- Raw physical direction. -/
@[internal] def shine (z : Pole) (b : Tile) : Glow :=
  hmvec (htrans (hm (plumb b)⁻¹)) (hzv (z b))

theorem raw_shine (z : Pole) (b : Tile) :
    hmvec (htrans (hm (plumb b))) (shine z b) = hzv (z b) := by
  unfold shine; generalize plumb b = a; standardize
  rw [mulVec_mulVec, ← transpose_mul,Units.inv_mul,transpose_one,one_mulVec]

scoped instance : Add (Pole.El) := ⟨fun x y => ★(x + y)⟩
scoped instance : Zero (Pole.El) := ⟨★(0)⟩
scoped instance : SMul ℤˢ (Pole.El) := ⟨fun k x => ★(k • x)⟩

theorem shine_add (z z' : Pole) (b : Tile) :
    shine (z+z') b = shine z b + shine z' b := by
  standardize; simp [mulVec_add]

theorem shine_zero (b : Tile) : shine 0 b = 0 := by standardize; simp

/-- Normalized to reference price at center t. -/
@[internal] def beam (t : ℝˢ) (z : Pole) (b : Tile) : Glow :=
  (colK t)⁻¹ • shine z b

theorem shine_eq (t : ℝˢ) (z : Pole) (b : Tile) :
    shine z b = colK t • beam t z b := by
  unfold beam
  have h := (colK_spec t).1; standardize with h; rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem shine_smul (l : ℤˢ) (z : Pole) (b : Tile) :
    shine (l • z) b = (l : ℝˢ) • shine z b := by
  unfold shine
  rw [show (l • z) b = l • z b by standardize; rfl, hzv_smul]
  standardize; rw [mulVec_smul]

theorem beam_add (t : ℝˢ) (z z' : Pole) (b : Tile) :
    beam t (z+z') b = beam t z b + beam t z' b := by
  unfold beam; rw [shine_add]; standardize; rw [smul_add]

theorem beam_zero (t : ℝˢ) (b : Tile) : beam t 0 b = 0 := by
  unfold beam; rw [shine_zero]; standardize; rw [smul_zero]

theorem beam_smul (t : ℝˢ) (l : ℤˢ) (z : Pole) (b : Tile) :
    beam t (l • z) b = (l : ℝˢ) • beam t z b := by
  unfold beam; rw [shine_smul]; standardize; rw [smul_comm]

theorem beam_shift (t u : ℝˢ) (z : Pole) (b : Tile) :
    beam t z b = hexp ((t-u)/2) • beam u z b := by
  unfold beam
  conv_rhs => rw [show u = t+(u-t) by ring, colK_add]
  generalize colK t = r; standardize
  rw [smul_smul,show t-(t+(u-t)) = -(u-t) by ring,
    _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]

@[internal] def pullPole (s : Move) (z : Pole) : Pole :=
  ★(fun b => (s.paint b).mat.valᵀ *ᵥ z (s.perm b))

theorem pullPole_apply (s : Move) (z : Pole) (b : Tile) :
    pullPole s z b = hmvec (htrans (hm (moveMat s b))) (z (moveTile s b)) := by
  standardize; rfl

theorem shine_pull (s : Move) (z : Pole) (b : Tile) :
    shine (pullPole s z) b =
    hmvec (htrans (hm (physical s b))) (shine z (moveTile s b)) := by
  have tr : ∀ a : HMatrix Col Col ℤ, hzm (htrans a) = htrans (hzm a) := by
    intro a; apply HMatrix.ext; simp
  rw [shine,pullPole_apply,hzv_hmvec,tr, ← hm_hzg, ← raw_shine z]
  rw [physical,hm_mul,hm_mul]
  standardize; rw [transpose_mul,transpose_mul,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem beam_pull (t : ℝˢ) (s : Move) (z : Pole) (b : Tile) :
    beam t (pullPole s z) b =
    hmvec (htrans (hm (physical s b))) (beam t z (moveTile s b)) := by
  unfold beam; rw [shine_pull]
  standardize; rw [mulVec_smul]

/-- Round to a desired normalized direction. -/
@[internal] def snap (t : ℝˢ) (v : Glow) : Pole :=
  ★[p := (★[f := frame, b := bitPlumb](fun j => panels (f j) 0 b) :
    Tile ⟶ᵢ HGL Col ℝ), K := colK t](fun b i => ⌊((p b).valᵀ *ᵥ (K • v)) i⌋)

theorem snap_error (t : ℝˢ) (v : Glow) (b : Tile) :
    hvnorm (beam t (snap t v) b - v) ≼ₐ[gS.v] (colK t)⁻¹ := by
  let u := hmvec (htrans (hm (plumb b))) (colK t • v)
  let r := hzv (snap t v b) - u
  have r1 (i : Col) : |r i| ≤ 1 := by
    unfold r u
    standardize
    exact (show ∀ x : ℝ, |(⌊x⌋ : ℤ) - x| ≤ (1:ℝ) from fun x =>
      abs_le.mpr (by constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x])) _
  have mag : gS.Mod (hvnorm r) := by trop [hvnorm_bound r (by trop) r1]
  have eq : beam t (snap t v) b - v =
      (colK t)⁻¹ • hmvec (htrans (hm (plumb b)⁻¹)) r := by
    unfold r u beam shine
    have p := (colK_spec t).1
    standardize with p
    rw [mulVec_sub, mulVec_mulVec, ← transpose_mul, Units.mul_inv,transpose_one,
      one_mulVec, smul_sub, smul_smul, inv_mul_cancel₀ p.ne',one_smul]
  rw [eq]
  trop [plumb_inv_mod b]

/-- Beam tracks a fixed physical direction to gS-tiny errors on most
tiles, remaining moderate on exceptional tiles too. -/
structure Tracks (t : ℝˢ) (z : Pole) (v : Glow) : Prop where
  dir : gS.Mod (hvnorm v)
  beamMod : ∀ b, gS.Mod (hvnorm (beam t z b))
  most : MostTiles fun b => gS.Tiny (hvnorm (Freeze.beam t z b - v))

section
variable {t : ℝˢ} {z z' : Pole} {v v' : Glow}

theorem Tracks.all (hv : gS.Mod (hvnorm v))
    (h : ∀ b, gS.Tiny (hvnorm (beam t z b - v))) : Tracks t z v :=
  ⟨hv, fun b => by
    rw [← sub_add_cancel (Freeze.beam t z b) v]
    trop [h b], MostTiles.all h⟩

theorem Tracks.zero : Tracks t 0 0 :=
  .all (by trop) (fun b => by rw [beam_zero,sub_self]; trop)

theorem Tracks.add (h : Tracks t z v) (k : Tracks t z' v') :
    Tracks t (z+z') (v+v') where
  dir := by trop [h.dir, k.dir]
  beamMod b := by rw [beam_add]; trop [h.beamMod b, k.beamMod b]
  most := (h.most.and k.most).mono fun b hb => by rw [beam_add,add_sub_add_comm]; trop

theorem Tracks.smul (h : Tracks t z v) (l : ℤˢ) (hl : gS.Mod (l:ℝˢ)) :
    Tracks t (l • z) ((l:ℝˢ) • v) where
  dir := by trop [h.dir]
  beamMod b := by rw [beam_smul]; trop [h.beamMod b]
  most := h.most.mono fun b hb => by
    rw [beam_smul,show (l:ℝˢ) • beam t z b - (l:ℝˢ) • v =
      (l:ℝˢ) • (beam t z b - v) by standardize; rw [smul_sub]]
    trop

@[internal] def swing (g : HGL Col ℝ) (v : Glow) : Glow :=
  hmvec (htrans (hm g)) v

theorem swing_sub (g g' : HGL Col ℝ) (v v' : Glow) :
    swing g v - swing g' v' = swing g (v-v') + hmvec (htrans (hm g - hm g')) v' := by
  standardize
  rw [mulVec_sub,transpose_sub,sub_mulVec]
  abel

theorem Tracks.pull {s : Move} {g : HGL Col ℝ} (h : Tracks t z v)
    (r : Realizes s g) : Tracks t (pullPole s z) (swing g v) where
  dir := by unfold swing; trop [h.dir,r.mild]
  beamMod b := by rw [beam_pull]; trop [r.tiles b,h.beamMod (moveTile s b)]
  most := ((h.most.pull (moveTile s)).and r.near).mono fun b hb => by
    rw [beam_pull, ← swing, swing_sub]
    unfold swing; trop [r.tiles b,h.dir]

end

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
