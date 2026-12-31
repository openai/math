module

public import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Grading

/-!
# Joint Jensen from box tests

The converse of `On.joint` for open domains, and auxiliary
regularity and box-test lemmas.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Rack Filter Set Topology
open scoped NNReal

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}

namespace RegOn

section Metric
variable {X Y : Type*} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]
  {x : K → X} {f g : K → ℝ}

lemma of_map {c : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith c f)
    (h : RegOn U (fun z => f (x z))) : RegOn U x where
  cont z hz := by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun _ => hf.le_mul_dist _ _) ?_
    simpa using (tendsto_iff_dist_tendsto_zero.mp (h.cont z hz)).const_mul (c : ℝ)
  bounded p hp := by
    obtain ⟨M,h⟩ := h.bounded p hp
    refine ⟨↑c * (M + dist 0 (f 0)), h.mono fun z hz => (hf.le_mul_dist _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((dist_triangle _ 0 _).trans (add_le_add hz le_rfl)) c.2

lemma fst {x : K → X × Y} (hx : RegOn U x) : RegOn U (fun z => (x z).1) :=
  hx.map (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ => by simp [Prod.dist_eq])

lemma snd {x : K → X × Y} (hx : RegOn U x) : RegOn U (fun z => (x z).2) :=
  hx.map (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ => by simp [Prod.dist_eq])

lemma dist (hx : RegOn U x) {y} (hy : RegOn U y) : RegOn U (fun z => dist (x z) (y z)) :=
  (hx.prodMk hy).map LipschitzWith.dist

lemma post [ProperSpace X] (hx : RegOn U x) {f : X → Y} (hf : Continuous f) :
    RegOn U (fun z => f (x z)) where
  cont z hz := hf.continuousAt.comp (hx.cont z hz)
  bounded p hp := by
    obtain ⟨M,hM⟩ := hx.bounded p hp
    obtain ⟨C,hC⟩ := ((isCompact_closedBall 0 M).image (hf.dist (continuous_const (y := 0)))).bddAbove
    exact ⟨C, hM.mono fun z hz => hC ⟨_,hz,rfl⟩⟩

lemma neg (hf : RegOn U f) : RegOn U (fun z => -f z) :=
  hf.post continuous_neg

lemma pow (hf : RegOn U f) (n : ℕ) : RegOn U (fun z => f z ^ n) :=
  hf.post (continuous_pow n)

lemma add (hf : RegOn U f) (hg : RegOn U g) : RegOn U (fun z => f z + g z) :=
  (hf.prodMk hg).post continuous_add

lemma sub (hf : RegOn U f) (hg : RegOn U g) : RegOn U (fun z => f z - g z) :=
  (hf.prodMk hg).post continuous_sub

lemma mul_real (hf : RegOn U f) (hg : RegOn U g) : RegOn U (fun z => f z * g z) :=
  (hf.prodMk hg).post continuous_mul

lemma congr' (hx : RegOn U x) (hU : IsOpen U)
    {y} (h : ∀ z, pt z ∈ U → x z = y z) : RegOn U y :=
  hx.congr fun p hp => ((tendsto_pt_cn p).eventually (hU.eventually_mem hp)).mono
    fun z hz => (h z hz).symm

variable [Lattice X] [Ranked X] [BT X] [BTMetric X]

lemma rank (hx : RegOn U x) : RegOn U (fun z => rk (x z)) :=
  hx.map BTMetric.lipschitz_rk

lemma gap (hx : RegOn U x) {y} (hy : RegOn U y) :
    RegOn U (fun z => gap (x z) (y z)) :=
  hx.rank.sub (hx.inf hy).rank

end Metric

variable [IsAlgClosed K] [CompleteSpace K] {f : K → ℝ}

lemma wpsh (hf : RegOn U f) (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ T : b.Test,
      f T.center ≤ T.source (fun z => f z)) : WPSHOn U f :=
  (boundPSH_of_tests (fun p hp => by simpa [Real.dist_eq] using hf.bounded p hp)
    (fun z hz => (hf.cont z hz).upperSemicontinuousAt) h).wpshOn hU

lemma harm (hf : RegOn U f) (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ T : b.Test,
      T.source (fun z => f z) = f T.center) : HarmOn U f :=
  (hf.wpsh hU (fun b hb T => (h b hb T).ge)).harmOn
    (hf.neg.wpsh hU (fun b hb T => by rw [Mean.neg, h b hb T]))

end RegOn

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {g g' : Gens S K} {x w : K → S A} {y : K → S B}

lemma RegOn.of_sum {a : A.Same B}
    (h : RegOn U (fun z => S.sum a (x z) (y z))) :
    RegOn U x ∧ RegOn U y := by
  obtain ⟨_,ha⟩ := S.exists_antilipschitz_sum a
  have h' : RegOn U (fun z => (x z, y z)) := .of_map ha h
  exact ⟨h'.fst, h'.snd⟩

variable [IsAlgClosed K] [CompleteSpace K]

lemma On.of_joint (hU : IsOpen U) (hr : ∀ {A} {x}, x ∈ g A → RegOn U x)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ T : b.Test, Joint T.test S (sample g b)) :
    On S U g where
  reg := hr
  rank hx := (hr hx).rank.harm hU (fun b hb T => (h b hb T).rank (sample_mem hx))
  test {p} hp _ _ hx y := by
    obtain ⟨W,hw,hx⟩ := hx.exists_nhds
    obtain ⟨V,hv,hV,hp⟩ := mem_nhds_iff.mp (inter_mem hw (hU.mem_nhds hp))
    have hvu := hv.trans inter_subset_right
    have hx := hx.of_shift_imp (fun h => h.mono (hv.trans inter_subset_left))
    have hr := hx.regOn (fun h => (hr h).mono hvu)
    refine (hr.gap (.const y)).wpsh hV (fun b hb T => ?_) p hp
    exact (h b (hb.trans hvu) T).test
      ((hx.of_shift_imp fun h => h.mono hb).in_sample T) y

end OAI.NumberTheory.Langlands.Jensen
