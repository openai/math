module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.EN.HeatKick
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Activation

Closure of `ActAPI`. The mixed-sign swap splits off both parts at
once, with squared error at most twice T times the deficit. By ray
contraction the split persists, and we can replace the message
factor by any later projection.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {K : LabelKit} {H : Geo K} {A N : ALab K} {M : Lab K} {T : ℝ}

/-- Product state with nominal auxiliary temperatures. -/
@[expose] noncomputable def separated (A N : Lab K) (T t : ℝ) (y : State H M) :=
  (anchor H A t ⊗ₑ anchor H N (T - t)) ⊗ₑ y

lemma joint_ray_separated (A N : Lab K) (T t : ℝ) (y : State H M) {s : ℝ} (hs : 0 ≤ s) :
    (joint H A N M).ray (separated A N T t y) s = separated A N T (t + s) y := by
  unfold separated
  rw [joint_ray_tens _ _ _ hs, warm_anchor, warm_anchor]
  congr 3
  ring

namespace Ready

variable {x : State H ((A.lab.prod N.lab).prod M)}

open Lab HeatKick


lemma split_joint [Split H] (h : Ready A N T x) {t : ℝ} (ht : T ≤ t) :
    dist ((joint ..).ray x t)
        (separated A.lab N.lab T t (split ((joint ..).ray x t)).2) ^ 2 ≤
      2 * t * deficit T x := by
  have ht0 := h.nonneg.trans ht
  have ka := plus (joint ..) (h.low A ((Map.fst ..).comp (.fst ..))) h.catalyst ht0
    (by linarith) (by
      intro s hs; rw [joint_spec _ _ _ _ hs]
      exact ((low_anchor H A (.id _) le_rfl).fst _).fst _)
  rw [zero_add] at ka
  have kn := minus (joint ..) (h.low N ((Map.snd ..).comp (.fst ..))) h.noise ht0
    (by linarith) (by
      intro s hs; rw [joint_spec _ _ _ _ hs]
      exact ((high_anchor H (.reg N) le_rfl).onSnd _).onFst _)
  refine ((ka.prod kn).swap ht0 ((negGate A).prod (negGate N)) ?_ _ (joint_tens ..)).trans ?_
  · rintro ⟨(a : A), (n : N)⟩ m ⟨(b : A), (p : N)⟩
    change (((a + (b + -a), n + p + (p + -(n + p))), m), b + -a + -(a + (b + -a)), p + -(n + p)) =
      (((b, p), m), -a, -n)
    rw [show a + (b + -a) = b by abel, show b + -a + -b = -a by abel,
      show p + -(n + p) = -n by abel, show n + p + -n = p by abel]
  · rw [HeatPlane.speed_sq, HeatPlane.tens_dot, HeatPlane.tens_dir, busemann_tensDir,
      HeatPlane.temp_dir, HeatPlane.temp_dir, busemann_thermalDir, busemann_thermalDir,
      lon_anchor, lon_anchor, HeatPlane.temp_dot, HeatPlane.temp_dot]
    unfold deficit; exact le_of_eq (by dsimp; ring)


lemma split_continued [Split H] (h : Ready A N T x) {t : ℝ} (ht : T ≤ t) :
    dist ((joint ..).ray x t) (result T x t) ≤ 4 * √(T * deficit T x) := by
  let ξ := joint H A.lab N.lab M
  let y := (split (ξ.ray x T)).2
  have a : 0 ≤ T * deficit T x := mul_nonneg h.nonneg h.deficit_nonneg
  have b {s : ℝ} (hs : T ≤ s) : dist (ξ.ray x s) (separated A.lab N.lab T s y)
      ≤ 2 * √(T * deficit T x) := by
    obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hs
    rw [← joint_ray_separated _ _ _ _ _ hu, ← ξ.ray_ray _ h.nonneg hu]
    apply (ξ.ray_dist_le ..).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt a]
    exact (h.split_joint le_rfl).trans (by linarith)
  have c := (dist_split_snd_le ..).trans (b (s := 2 * T) (by linarith [h.nonneg]))
  rw [separated, split_tens] at c
  have d : dist (separated A.lab N.lab T t y) (result T x t) ≤ 2 * √(T * deficit T x) := by
    rw [separated, result, dist_tens_tens_left, dist_comm]
    exact c
  exact (dist_triangle ..).trans ((add_le_add (b ht) d).trans (by linarith))


lemma active [Split H] (h : Ready A N T x) : Activation T x where
  nonneg := h.deficit_nonneg
  split hs := (h.split_continued hs).trans (by gcongr; norm_num)
  successive := by
    let E := T * deficit T x + T * √(T * deficit T x * rate H M)
    have e : T * deficit T x ≤ E := le_add_of_nonneg_right (mul_nonneg h.nonneg (by positivity))
    have hE := (mul_nonneg h.nonneg h.deficit_nonneg).trans e
    have b : dist (cool (noisePiece ..) (heat (catPiece ..) x T) T) ((joint ..).ray x T)
        ≤ 2 * √E := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hE]
      exact (h.two h.nonneg).trans (le_of_eq (by dsimp [E]; ring))
    apply (dist_triangle ..).trans
    apply (add_le_add b (h.split_continued le_rfl)).trans
    change _ ≤ 20 * √E
    linarith [Real.sqrt_nonneg E, Real.sqrt_le_sqrt e]

end Ready

theorem actAPI : ActAPI where
  activation _ _ := Ready.active
  joint_spec := joint_spec
  reduced_sq ht x := reduced_sq x ht

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
