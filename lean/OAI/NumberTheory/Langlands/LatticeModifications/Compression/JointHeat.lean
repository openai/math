module

public import OAI.NumberTheory.Langlands.HeatTwo
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.EN.GradeEntropy

/-!
# The joint heating direction

Paper 4, `heat:activation`: we read directly in direction catalyst
minus noise. We absorb the two separate deficits by the joint
deficit, and estimate the cost of replacing this heat by two successive
heats. As in the manuscript, the total direction lets us control the
difference-speed by just the message rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {K : LabelKit} (H : Geo K) (A N M : Lab K)

open HeatPlane

/-- Flat chart of temperatures on the three registers. -/
def chamber : HeatPlane (State H ((A.prod N).prod M)) ((ℝ × ℝ) × ℝ) :=
  ((temp H A).tens (temp H N)).tens (temp H M)

lemma chamber_pt (u : (ℝ × ℝ) × ℝ) :
    (chamber H A N M).pt u =
      (anchor H A u.1.1 ⊗ₑ anchor H N u.1.2) ⊗ₑ anchor H M u.2 := rfl

lemma chamber_dot (u v : (ℝ × ℝ) × ℝ) :
    (chamber H A N M).dot u v =
      u.1.1 * v.1.1 * rate H A + u.1.2 * v.1.2 * rate H N + u.2 * v.2 * rate H M := rfl


lemma chamber_shift (u : (ℝ × ℝ) × ℝ) (r : ℝ) :
    DirShift ((chamber H A N M).dir u) ((chamber H A N M).dir (u + ((r, r), r))) r := by
  intro t ht
  rw [ray_zero _ _ ht, ray_zero _ _ ht]
  simp [chamber_pt, warm_tens, warm_anchor]

lemma chamber_catPiece :
    readDir H (catPiece A N M) = (chamber H A N M).dir ((1, 0), 0) := by
  apply Tits.unique 0
  intro t ht
  rw [readDir_ray _ _ ht, ray_zero _ _ ht, catPiece, readLine_comp, readLine_fst]
  simp [chamber_pt]
  exact push_refl _

lemma chamber_noisePiece :
    coolDir H (noisePiece A N M) = (chamber H A N M).dir ((0, -1), 0) := by
  apply Tits.unique 0
  intro t ht
  rw [coolDir_ray _ _ ht, ray_zero _ _ ht, noisePiece, readLine_comp, readLine_snd]
  simp [chamber_pt]
  exact push_refl _

variable {t T : ℝ}

lemma joint_spec (ht : 0 ≤ t) :
    (joint H A N M).ray 0 t = (anchor H A t ⊗ₑ anchor H N (-t)) ⊗ₑ 0 := by
  have : ∃ ξ : Tits (State H ((A.prod N).prod M)), ∀ t : ℝ, 0 ≤ t →
      ξ.ray 0 t = (anchor H A t ⊗ₑ anchor H N (-t)) ⊗ₑ 0 :=
    ⟨(chamber H A N M).dir ((1, -1), 0), fun _ hs => by
      rw [ray_zero _ _ hs]; simp [chamber_pt]⟩
  exact Classical.epsilon_spec this t ht


lemma chamber_joint : joint H A N M = (chamber H A N M).dir ((1, -1), 0) :=
  Tits.unique 0 fun _ ht => by
    rw [joint_spec _ _ _ _ ht, ray_zero _ _ ht]
    simp [chamber_pt]

lemma joint_speed : dist (joint H A N M) 0 ^ 2 = rate H A + rate H N := by
  rw [chamber_joint, speed_sq]; simp [chamber_dot]

lemma lon_joint (x : State H ((A.prod N).prod M)) (ht : 0 ≤ t) :
    lon ((joint H A N M).ray x t) = lon x + t * (rate H A - rate H N) := by
  rw [lon_ray _ _ ht, joint_spec _ _ _ _ zero_le_one,
    lon_tens, lon_tens, lon_anchor, lon_anchor, lon_zero]
  ring

lemma joint_tens : joint H A N M = tensDir
    (((temp H A).tens (temp H N)).dir (1, -1)) 0 := by
  rw [chamber_joint, chamber, tens_dir, dir_zero]

variable {H A N M}

lemma joint_ray_tens (a : State H A) (n : State H N) (y : State H M) (ht : 0 ≤ t) :
    (joint H A N M).ray ((a ⊗ₑ n) ⊗ₑ y) t = (warm a t ⊗ₑ warm n (-t)) ⊗ₑ y := by
  rw [joint_tens, tens_dir, tensDir_ray, tensDir_ray, temp_dir, temp_dir,
    thermalDir_ray _ _ _ ht, thermalDir_ray _ _ _ ht, Tits.zero_ray]
  simp


variable (x : State H ((A.prod N).prod M))

lemma reduced_form (ht : 0 ≤ T) :
    let ξ := (chamber H A N M).dir ((0, -T), -(T / 2))
    dist x 0 ^ 2 - T * lon x + T ^ 2 * rate H M / 4 + T * deficit T x =
      dist x 0 ^ 2 + dist ξ 0 ^ 2 - 2 * ξ.busemann 0 x := by
  dsimp only
  rw [speed_sq, chamber_dot]
  dsimp only
  have e : ((0, -T), -(T / 2)) = (T / 2) • (((1, -1), 0) + (((-1, -1), -1) : (ℝ × ℝ) × ℝ)) := by
    ext <;> simp; ring
  rw [e, smul _ _ _ (by positivity), (chamber_shift ..).busemann, deficit, chamber_joint]
  ring

lemma reduced_sq (ht : 0 ≤ T) :
    reduced T x ^ 2 = dist x 0 ^ 2 - T * lon x + T ^ 2 * rate H M / 4 + T * deficit T x := by
  apply Real.sq_sqrt
  rw [reduced_form _ ht]
  let ξ := (chamber H A N M).dir ((0, -T), -(T / 2))
  have h := le_trans (le_abs_self _) (ξ.abs_busemann 0 x)
  rw [dist_comm (0 : State H _)] at h
  linarith [sq_nonneg (dist x 0 - dist ξ 0)]


lemma joint_busemann_le :
    (joint H A N M).busemann 0 x ≤ entropy (catPiece ..) x +
      (coolDir H (noisePiece ..)).busemann 0 x := by
  rw [entropy, chamber_joint, chamber_catPiece, chamber_noisePiece]
  rw [show ((1, -1), 0) = ((1, 0), 0) + (((0, -1), 0) : (ℝ × ℝ) × ℝ) by ext <;> simp]
  exact (chamber ..).subadd _ _ _

lemma joint_two (ht : 0 ≤ t) {D : ℝ}
    (h : entropy (catPiece ..) x + (coolDir H (noisePiece ..)).busemann 0 x -
      (joint H A N M).busemann 0 x ≤ D) :
    dist (cool (noisePiece ..) (heat (catPiece ..) x t) t) ((joint H A N M).ray x t) ^ 2 ≤
      4 * t * (D + √(t * D * rate H M)) := by
  rw [entropy, chamber_catPiece, chamber_noisePiece, chamber_joint] at h
  let P := chamber H A N M
  let u : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let v : (ℝ × ℝ) × ℝ := ((0, -1), 0) + ((1, 1), 1)
  have hf := chamber_shift H A N M ((0, -1), 0) 1
  have hg := chamber_shift H A N M ((1, -1), 0) 1
  rw [show _ + _ = u + v by ext <;> simp [u, v]] at hg
  have gap : (P.dir u).busemann 0 x + (P.dir v).busemann 0 x -
      (P.dir (u + v)).busemann 0 x ≤ D := by
    rw [hf.busemann, hg.busemann, ← add_sub_assoc, sub_sub_sub_cancel_right]
    exact h
  have dot : P.dot (v - u) (v - u) = rate H M := by simp [P, chamber_dot, u, v]

  have b := P.decrease_bound u v x ht gap ((min_le_left ..).trans dot.le)
  rw [heat, cool, chamber_catPiece, chamber_noisePiece, chamber_joint, ← dist_warm _ _ (t * 1),
    ← hf.ray _ ht, ← hg.ray _ ht]
  exact (P.two u v x ht).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans
    (le_of_eq (by ring)))



namespace Ready

variable {A₀ N₀ : ALab K} [Split H] {z : State H ((A₀.lab.prod N₀.lab).prod M)}

lemma cat_entropy (h : Ready A₀ N₀ T z) : entropy (catPiece ..) z ≤ 0 :=
  (h.low A₀ (catPiece ..).toMap).entropy_nonpos

lemma noise_busemann (h : Ready A₀ N₀ T z) :
    (coolDir H (noisePiece ..)).busemann 0 z ≤ T * rate H N₀.lab :=
  High.coolDir_le (L := N₀) h.noise

lemma cat_le_deficit (h : Ready A₀ N₀ T z) :
    -entropy (catPiece ..) z ≤ deficit T z := by
  unfold deficit
  linarith [h.noise_busemann, joint_busemann_le z]

lemma deficit_nonneg (h : Ready A₀ N₀ T z) : 0 ≤ deficit T z :=
  (neg_nonneg.mpr h.cat_entropy).trans h.cat_le_deficit

lemma two (h : Ready A₀ N₀ T z) {t : ℝ} (ht : 0 ≤ t) :
    dist (cool (noisePiece ..) (heat (catPiece ..) z t) t)
        ((joint ..).ray z t) ^ 2 ≤
      4 * t * (deficit T z + √(t * deficit T z * rate H M)) :=
  joint_two z ht (by unfold deficit; linarith [h.cat_entropy, h.noise_busemann])

end Ready

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
