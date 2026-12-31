module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.HeatKick
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.EN.GradeEntropy
import OAI.NumberTheory.Langlands.CAT0Flat
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.Tactic.LinearCombination

/-!
# Length estimate

Even though we use projection at finite heat time rather than
grading, the residual Busemann deficit after projection is controlled:
apply convexity of squared distance to products along the joint ray.
Bound slope below at 2T by splitting at T; bound it above by the
Busemann drop to projection (energy inequality). Thus also control
the length of the projected auxiliary.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

private lemma slope {X : Type*} [MetricSpace X] [CAT0 X] (ξ : Tits X) (x p y : X)
    {t : ℝ} (ht : 0 < t)
    (min : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → dist (ξ.ray x t) p ≤ dist (ξ.ray x t) (interp y p s)) :
    0 ≤ dist x y ^ 2 + 2 * t * ξ.busemann (ξ.ray x t) p := by
  apply CAT0.le_of_le_add_mul (t ^ 2 * dist ξ 0 ^ 2)
  intro u hu _
  let s := t / (t + u * t)
  have s0 : 0 < s := by unfold s; positivity
  have s1 : s ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have e : 1 - s = u * s := by unfold s; field_simp; ring
  let q := ξ.ray x t
  let r := ξ.ray q (u * t)
  have qr : interp x r s = q := by
    unfold s r q
    rw [ξ.ray_ray _ ht.le (by positivity),
      ξ.interp_ray_div _ ht.le (le_add_of_nonneg_right (by positivity))]
  have conv := dist_interp_interp_le x r y p s0.le s1
  rw [qr] at conv
  have sq : dist q p ^ 2 ≤ (1 - s) * dist x y ^ 2 + s * dist r p ^ 2 := by
    apply (pow_le_pow_left₀ dist_nonneg ((min s s0.le s1).trans conv) 2).trans
    have := sub_nonneg.mpr s1
    linear_combination s * (1 - s) * sq_nonneg (dist x y - dist r p)
  have energy := ξ.dist_ray_sq_le q p (mul_nonneg hu.le ht.le)
  rw [e] at sq
  have := sub_nonneg.mpr s1
  apply (mul_le_mul_iff_right₀ (mul_pos hu s0)).mp
  linear_combination sq + s * energy + (1 - s) * sq_nonneg (dist q p)


variable {K : LabelKit} {H : Geo K} {M A N : Lab K} {T : ℝ}

namespace Ready

open HeatPlane

variable {C L : ALab K} [Split H] {x : State H ((C.lab.prod L.lab).prod M)}

lemma projected_drop (h : Ready C L T x) :
    let ξ := joint H C.lab L.lab M
    let z := ξ.ray x (2 * T)
    ξ.busemann 0 z - ξ.busemann 0 (splitProj z) ≤ deficit T x := by
  intro ξ z
  let q := ξ.ray x T
  let y := separated C.lab L.lab T T (split q).2
  have dy : dist q y ^ 2 ≤ 2 * T * deficit T x := h.split_joint le_rfl
  have e : ξ.ray q T = z := by rw [ξ.ray_ray _ h.nonneg h.nonneg, ← two_mul]
  rcases eq_or_lt_of_le h.nonneg with ht|ht
  · have qy : q = y := by
      apply dist_eq_zero.mp
      exact sq_eq_zero_iff.mp (le_antisymm (dy.trans (by rw [← ht]; simp)) (sq_nonneg _))
    have hz : IsSplit z := by
      rw [← e, ← ht, Tits.ray_zero, qy]
      exact isSplit_tens ..
    rw [hz.splitProj_eq, sub_self]; exact h.deficit_nonneg
  have sl := slope ξ q (splitProj z) y ht (fun s _ _ => by
    rw [e]
    unfold y separated splitProj
    rw [interp_tens]
    exact splitProj_min ..)
  rw [e, ← ξ.busemann_sub 0] at sl
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * T by positivity)).mp
  linear_combination sl + dy


lemma projected_caps (h : Ready C L T x) {t : ℝ} (ht : 0 ≤ t) :
    let p := split ((joint ..).ray x t)
    Low C (.fst ..) p.1 t ∧ High ((Shift.reg L).onSnd _) p.1 (T - t) ∧ LowAll p.2 0 := by
  refine ⟨(splitRetraction_split H).low_fst _ ?_, (splitRetraction_split H).high_fst ?_,
    fun D f => (splitRetraction_split H).low_snd f ?_⟩
  · suffices Low C ((Lab.Map.fst ..).comp (.fst ..)) ((joint ..).ray x t) (0 + t * 1) by simpa
    refine (h.low C _).ray _ (fun _ hs => ?_) ht
    rw [joint_spec _ _ _ _ hs, mul_one]
    exact ((low_anchor H C (.id _) le_rfl).fst _).fst _
  · rw [show T - t = T + t * (-1) by ring]
    refine h.noise.ray _ (fun _ hs => ?_) ht
    rw [joint_spec _ _ _ _ hs, mul_neg_one]
    exact ((high_anchor H (.reg L) le_rfl).onSnd _).onFst _
  · rw [show (0:ℝ) = 0 + t * 0 by ring]
    refine (h.low D _).ray _ (fun _ hs => ?_) ht
    rw [joint_spec _ _ _ _ hs, mul_zero, ← anchor_zero H M]
    exact (low_anchor H D f le_rfl).snd _

lemma low_extract (h : Ready C L T x) : LowAll (extract T x) 0 :=
  (h.projected_caps (mul_nonneg (by norm_num) h.nonneg)).2.2


private lemma aux_gap {p : State H (C.lab.prod L.lab)} {l u : ℝ}
    (lo : Low C (.fst ..) p l) (hi : High ((Shift.reg L).onSnd _) p u) :
    |lon p - (l * rate H C.lab + u * rate H L.lab)| ≤
      u * rate H L.lab - l * rate H C.lab -
        (((temp H _).tens (temp H _)).dir (1, -1)).busemann 0 p := by
  have h₁ := Low.entropy_fst_le lo
  have h₂ := High.coolDir_le (p := Piece.snd ..) hi
  let P := (temp H C.lab).tens (temp H L.lab)
  have r : P.dir (1, 0) = readDir H (.fst ..) := by
    unfold P
    rw [readDir_fst, tens_dir, dir_zero, temp_dir]
  have s : P.dir (0, -1) = coolDir H (.snd ..) := by
    refine Tits.unique 0 fun t ht => ?_
    rw [P.ray_zero _ ht, coolDir_ray _ _ ht, readLine_snd]
    simp [P, tens_pt, temp_pt]
  have f : (coolDir H (.snd ..)).busemann 0 p = entropy (.fst ..) p + lon p := by
    rw [busemann_coolDir, entropy_eq (Piece.snd C.lab L.lab).compl (Piece.fst ..) (fun _ _ => Iff.rfl)]
  have h₃ := P.subadd (1, 0) (0, -1) p
  rw [show _ + _ = ((1, -1) : ℝ × ℝ) by ext <;> simp, r, s, ← entropy] at h₃
  apply abs_sub_le_iff.mpr; constructor <;> linarith


lemma length (h : Ready C L T x) :
    |lon (extract T x) - (lon x - T * rate H L.lab)| ≤ 2 * deficit T x := by
  have ht : 0 ≤ 2 * T := mul_nonneg (by norm_num) h.nonneg
  let ξ := joint H C.lab L.lab M
  let z := ξ.ray x (2 * T)
  have sp : lon (split z).1 + lon (extract T x) =
      lon x + (2 * T) * (rate H C.lab - rate H L.lab) :=
    (lon_split z).trans (lon_joint _ _ _ _ _ ht)
  have f : ξ.busemann 0 (splitProj z) =
      (((temp H _).tens (temp H _)).dir (1, -1)).busemann 0 (split z).1 := by
    unfold ξ
    rw [joint_tens, splitProj, busemann_tensDir, Tits.zero_busemann, add_zero]
  have d : ξ.busemann 0 z - ξ.busemann 0 (splitProj z) ≤ deficit T x :=
    h.projected_drop
  rw [ξ.busemann_ray' _ _ ht, joint_speed, f, deficit] at d
  have a := aux_gap (h.projected_caps ht).1 (h.projected_caps ht).2.1
  rw [abs_sub_le_iff] at a
  unfold deficit
  apply abs_sub_le_iff.mpr; constructor <;> linarith

end Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
