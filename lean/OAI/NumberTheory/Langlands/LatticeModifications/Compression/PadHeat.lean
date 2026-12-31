module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.EN.Canvas
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.GradeEntropy

/-!
# Pad comparison

Paper 4 `comp:pad` at finite stage. A padded presentation descends to
the unpadded presentation after jointly heating the pad and activating.
Comparing this heat with pad heat after activation also controls the
pad entropy.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab HeatPlane

variable {K : LabelKit} {H : Geo K} {A N : ALab K} {M P : Lab K} {T : ℝ}

local notation "AN" => Lab.prod (ALab.lab A) (ALab.lab N)

private lemma pad_compare [Split H]
    {x : State H ((AN).prod M)} {y : State H ((AN).prod (M.prod P))}
    (hx : Ready A N T x) (hy : Ready A N T y)
    (g : Gate ((AN).prod (M.prod P)) (((AN).prod M).prod P))
    (hg : push g y = x ⊗ₑ 0)
    (preserve : ∀ a, (g a).2 = a.2.2)
    (move : ∀ (r s : ℝ) (z : State H M),
      push g (separated A.lab N.lab s r (z ⊗ₑ anchor H P r)) =
        separated A.lab N.lab s r z ⊗ₑ anchor H P r) :
    deficit T y ≤ deficit T x ∧
    dist (heat (.snd ..) (extract T y) T) (extract T x ⊗ₑ anchor H P T) ≤
      100 * √(T * deficit T x + T * √(T * deficit T x * rate H P)) := by
  let D := ((temp H A.lab).tens (temp H N.lab)).tens ((temp H M).tens (temp H P))
  let e : (ℝ × ℝ) × ℝ × ℝ := ((1, -1), (0, 0))
  let f : (ℝ × ℝ) × ℝ × ℝ := ((0, 0), (0, 1))
  let p : Piece ((AN).prod (M.prod P)) P := (Piece.snd ..).comp (.snd ..)
  have he : D.dir e = joint .. :=
    Tits.unique 0 fun _ ht => by
      rw [D.ray_zero _ ht, joint_spec _ _ _ _ ht]
      simp [D, e, tens_pt, temp_pt]
  have hf : D.dir f = readDir H p :=
    Tits.unique 0 fun _ ht => by
      rw [D.ray_zero _ ht, readDir_ray _ _ ht, readLine_comp, readLine_snd]
      simp [D, f, tens_pt, temp_pt]
      exact (push_swap ..).symm
  have hef : SendsDir g (D.dir (e + f)) (tensDir (joint ..) (thermalDir H P 1)) := by
    intro r hr
    rw [D.ray_zero _ hr, tensDir_zero_ray _ _ hr, joint_spec _ _ _ _ hr,
      thermalDir_ray _ _ _ hr]
    simpa [D, e, f, tens_pt, temp_pt, separated, zero_warm] using move r 0 0
  have xf : (D.dir f).busemann 0 y = 0 := by
    rw [hf, ← entropy, ← entropy_push_of g p (Piece.snd ..) _ y, hg, entropy_snd, lon_zero,
      neg_zero]
    intro a b; change _ ↔ (g a).2 = (g b).2; rw [preserve, preserve]; rfl

  have gap :
      (D.dir e).busemann 0 y + (D.dir f).busemann 0 y - (D.dir (e + f)).busemann 0 y =
        deficit T x - deficit T y := by
    rw [← hef.busemann, hg, busemann_tensDir, Tits.busemann_self, xf, he, deficit, deficit]; ring
  have le : deficit T y ≤ deficit T x := by linarith [D.subadd e f y]
  refine ⟨le, ?_⟩
  have ht := hx.nonneg
  let E := T * deficit T x + T * √(T * deficit T x * rate H P)
  have hE : T * deficit T x ≤ E := le_add_of_nonneg_right (by positivity)
  have hE0 := (mul_nonneg ht hx.deficit_nonneg).trans hE
  have ef : dist (heat p ((joint ..).ray y T) T) ((D.dir (e + f)).ray y T) ≤ 2 * √E := by
    rw [heat, ← hf, ← he]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hE0]
    have b := D.decrease_bound e f y ht (gap.le.trans (sub_le_self _ hy.deficit_nonneg))
      (min_le_right ..)
    rw [show D.dot f f = rate H P by simp [D, f, tens_dot, temp_dot]] at b
    exact ((D.two e f y ht).trans (mul_le_mul_of_nonneg_left b (by positivity))).trans
      (le_of_eq (by dsimp [E]; ring))

  let r := separated A.lab N.lab T T (extract T x ⊗ₑ anchor H P T)
  have er : dist ((D.dir (e + f)).ray y T) r ≤ 4 * √E := by
    rw [← dist_push g, hef.ray, move, hg, tensDir_ray, thermalDir_ray _ _ _ ht, mul_one,
      zero_warm, dist_tens_tens_right]
    exact (hx.split_continued le_rfl).trans (by gcongr)
  let s := heat p (result T y T) T
  have sy : dist s (heat p ((joint ..).ray y T) T) ≤ 4 * √E := by
    rw [dist_comm]
    apply ((dist_heat_le ..).trans (hy.split_continued le_rfl)).trans
    have := (mul_le_mul_of_nonneg_left le ht).trans hE
    gcongr
  have sr := (dist_triangle ..).trans (add_le_add sy ((dist_triangle ..).trans (add_le_add ef er)))
  unfold s result p r separated at sr
  rw [heat_comp_snd, dist_tens_tens_left] at sr
  exact sr.trans (by change _ ≤ 100 * √E; linarith [Real.sqrt_nonneg E])


lemma pad_heat [Split H]
    {x : State H ((AN).prod M)} {y : State H ((AN).prod (M.prod P))}
    (hx : Ready A N T x) (hy : Ready A N T y)
    (f : Map P A.lab)
    (he : tile id y =
      tile (fun i => ((((i.1.1:A) + f i.2.2), i.1.2), i.2.1)) x *
      tile (fun i => i.2.2) (0 : State H P)) :
    deficit T y ≤ deficit T x ∧
    dist (heat (.snd ..) (extract T y) T) (extract T x ⊗ₑ anchor H P T) ≤
      100 * √(T * deficit T x + T * √(T * deficit T x * rate H P)) := by
  let g := ((catShift A N.lab (M.prod P)).byMap
    (f.comp ((Map.snd ..).comp (.snd ..))) (fun _ _ => rfl)).trans (Gate.assoc ..).symm
  apply pad_compare hx hy g _ (fun _ => rfl)
  · intro r s z
    rw [← tile_iff_push, separated, separated]
    simp only [tile_tens]
    have k := (high_anchor H (.reg A) (le_refl r)).tile_shift
      (fun i : (AN).prod (M.prod P) => i.2.2) (b := fun i => i.1.1)
      (b' := fun i => (g i).1.1.1) f (fun _ => rfl)
    erw [← mul_assoc, mul_comm _ (tile _ (anchor H P r)), ← mul_assoc, ← mul_assoc, k]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ _ (tile _ z)]
    exact mul_comm _ _
  · rw [← tile_iff_push, tile_tens]
    exact he

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
