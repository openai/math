module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Echo
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# First-distance metric for local comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


open _root_.MeasureTheory

/-- First distance (d₁), taking two flags in the same rack. -/
def mist {X : Rack} {A} (x y : X.Flag A) : ℝ := x.d1 y

variable {X : Rack} {A : Alphabet} (x y z : X.Flag A)

lemma mist_nonneg : 0 ≤ mist x y := by
  unfold mist Score.d1
  exact integral_nonneg fun _ => abs_nonneg _

lemma mist_comm : mist x y = mist y x := by
  simp only [mist, Score.d1_eq_integral]
  exact integral_congr_ae (.of_forall fun _ => rdist_comm _ _)

@[simp] lemma mist_self : mist x x = 0 := by simp [mist, Score.d1_eq_integral]

lemma mist_triangle : mist x z ≤ mist x y + mist y z := by
  simp only [mist, Score.d1_eq_integral]
  have i := Score.integrable_rdist_ge x.l2.l1 y.l2.l1
  have j := Score.integrable_rdist_ge y.l2.l1 z.l2.l1
  rw [← integral_add i j]
  exact integral_mono (Score.integrable_rdist_ge x.l2.l1 z.l2.l1)
    (i.add j) (fun _ => rdist_triangle _ _ _)

@[simp] lemma mist_run {B} (p : Port A B) : mist (X.run p x) (X.run p y) = mist x y :=
  X.d1_run p x y


@[simp] lemma mist_rename (p : Equiv.Perm A) : mist (rename p x) (rename p y) = mist x y :=
  mist_run ..

lemma mist_le_dist : mist x y ≤ dist x y := by
  apply (Score.d1_le_sqrt_mul_d2 x.l2 y.l2).trans
  change _ * dist x y ≤ _
  rw [X.rk_top]
  exact mul_le_of_le_one_left dist_nonneg (sqrt_le_one.mpr X.rank_le_one)

lemma dist_sq_mist {x y : X.Flag A} {r : ℝ} (hr : 0 ≤ r)
    (hx : x.InRange (-r) r) (hy : y.InRange (-r) r) :
    dist x y ^ 2 ≤ 2*r * mist x y := by
  -- as in Defect
  change x.d2 y ^ 2 ≤ 2*r * x.d1 y
  rw [Score.d2_sq x.l2 y.l2]
  linarith only [(abs_le.mp (x.abs_pair_sub_le_d1 y hr hx)).2,
    (abs_le.mp (x.abs_pair_sub_le_d1 y hr hy)).1,
    Score.pair_comm x.toScore y.toScore]

lemma mist_add_same : mist (x + z) (y + z) ≤ mist x y :=
  Score.d1_contract_add x.l2.l1 y.l2.l1 z.l2.l1

lemma mist_add (w : X.Flag A) : mist (x + y) (z + w) ≤ mist x z + mist y w := by
  apply (mist_triangle _ (z + y) _).trans
  apply add_le_add (mist_add_same ..)
  rw [add_comm z y, add_comm z w]
  exact mist_add_same ..

lemma mist_clip (a b : ℝ) : mist (x.clip a b) (y.clip a b) ≤ mist x y :=
  Score.d1_clip_le x.l2.l1 y.l2.l1 a b

lemma mist_addConst (t : ℝ) : mist (x.addConst t) (y.addConst t) ≤ mist x y := by
  simp only [mist, Score2.toScore_addConst, Score.addConst_eq_add]
  exact mist_add_same x y (.constant t)

lemma mist_scale {t : ℝ} (ht : 0 ≤ t) :
    mist (x.scale t) (y.scale t) ≤ t * mist x y := by
  apply Score.d1_map_le (K := ⟨t,ht⟩) x.l2.l1 y.l2.l1
  · exact fun a b h => mul_le_mul_of_nonneg_left h (le_max_right ..)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp [Real.dist_eq, ← mul_sub, abs_mul, max_eq_left ht, abs_of_nonneg ht]
  exact le_rfl

lemma clip_affine {t : ℝ} (ht : 0 < t) (u a b : ℝ) :
    ((x.scale t).addConst u).clip a b =
      ((x.clip ((a-u)/t) ((b-u)/t)).scale t).addConst u := by
  apply Score2.ext
  funext r
  simp only [Score2.toScore_clip, Score.ge_clip, Score2.toScore_addConst, Score.ge_addConst,
    Score2.toScore_scale, Score.ge_scale _ ht, div_le_div_iff_of_pos_right ht,
    sub_le_sub_iff_right]

lemma mist_triangle4 (w : X.Flag A) :
    mist x w ≤ mist x y + mist y z + mist z w :=
  (mist_triangle _ z _).trans (add_le_add_left (mist_triangle _ y _) _)

lemma mist_play (Y : Screen S) (a b : S.Flag A) :
    mist (Y.play a) (Y.play b) ≤ mist a b :=
  (Y.d1_play a b).trans_le (mul_le_of_le_one_left (mist_nonneg ..) Y.rank_le_one)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
