module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Lipschitz bound for chord interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter
open scoped NNReal

open scoped Topology unitInterval

variable {X A : Type*} [MetricSpace X] [Space X] [PseudoMetricSpace A]
    {s : Set A} {f k : A → X} {t : A → I}

lemma chord_lip {L : ℝ≥0} (hf : LipschitzOnWith L f s) (hk : LipschitzOnWith L k s)
    (r : I) : LipschitzOnWith L (fun x => chord (f x) (k x) r) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine (dist_chord_le ..).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (hf.dist_le_mul _ hx _ hy) (sub_nonneg.mpr r.2.2))
    (mul_le_mul_of_nonneg_left (hk.dist_le_mul _ hx _ hy) r.2.1)).trans ?_
  exact le_of_eq (by ring)

lemma fuse_lip {L T d : ℝ≥0} (hf : LipschitzOnWith L f s) (hk : LipschitzOnWith L k s)
    (ht : LipschitzOnWith T t s) (hd : ∀ x ∈ s, dist (f x) (k x) ≤ d) :
    LipschitzOnWith (L + T*d) (fun x => chord (f x) (k x) (t x)) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine (dist_triangle _ (chord (f y) (k y) (t x)) _).trans ?_
  rw [dist_chord_time,NNReal.coe_add,add_mul]
  apply add_le_add
  · exact (chord_lip hf hk (t x)).dist_le_mul _ hx _ hy
  · refine (mul_le_mul (ht.dist_le_mul _ hx _ hy) (hd y hy) dist_nonneg (by positivity)).trans ?_
    rw [NNReal.coe_mul,mul_right_comm]

lemma fuse_loc (hf : LocallyLipschitzOn s f) (hk : LocallyLipschitzOn s k)
    (ht : LocallyLipschitzOn s t) :
    LocallyLipschitzOn s (fun x => chord (f x) (k x) (t x)) := by
  intro x hx
  let d : ℝ≥0 := ⟨dist (f x) (k x) + 1, by positivity⟩
  have hd : {y | dist (f y) (k y) < d} ∈ 𝓝[s] x :=
    ((hf.continuousOn x hx).dist (hk.continuousOn x hx))
      (Iio_mem_nhds (show dist (f x) (k x) < d from lt_add_one _))
  obtain ⟨a,_,ha,hf⟩ := hf hx
  obtain ⟨b,_,hb,hk⟩ := hk hx
  obtain ⟨c,_,hc,ht⟩ := ht hx
  refine ⟨max a b + c*d, _, inter_mem (inter_mem ha hb) (inter_mem hc hd), ?_⟩
  exact fuse_lip ((hf.mono fun _ h => h.1.1).weaken (le_max_left _ _))
    ((hk.mono fun _ h => h.1.2).weaken (le_max_right _ _))
    (ht.mono fun _ h => h.2.1) (fun _ h => le_of_lt h.2.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
