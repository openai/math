module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Local regularity under chord interpolation

Helpers for *Arithmetic estimates*, e.g. §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

section
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

lemma Hold.pairWith {f : S → X} {g : S → Y} (hf : Hold f) (hg : Hold g) :
    Hold fun x => (f x, g x) := by
  intro t z hz
  obtain ⟨K, a, ha, U, u, fu⟩ := hf t z hz
  obtain ⟨L, b, hb, V, v, gv⟩ := hg t z hz
  let s := U ∩ V ∩ ball z (1/2)
  have d (x) (hx : x ∈ s) (y) (hy : y ∈ s) : edist x y ≤ 1 := by
    rw [edist_dist, ENNReal.ofReal_le_one]
    linarith only [mem_ball.mp hx.2, mem_ball.mp hy.2, dist_triangle_right x y z]

  refine ⟨max K L, min a b, lt_min ha hb, s, inter_mem (inter_mem u v)
    (ball_mem_nhds z (by norm_num)), fun x hx y hy => max_le ?_ ?_⟩
  · refine (fu x hx.1.1 y hy.1.1).trans (mul_le_mul'
      (by exact_mod_cast le_max_left K L)
      (ENNReal.rpow_le_rpow_of_exponent_ge (d x hx y hy) ?_))
    exact_mod_cast min_le_left a b
  · refine (gv x hx.1.2 y hy.1.2).trans (mul_le_mul'
      (by exact_mod_cast le_max_right K L)
      (ENNReal.rpow_le_rpow_of_exponent_ge (d x hx y hy) ?_))
    exact_mod_cast min_le_right a b

lemma Hold.thenLocal {f : S → X} {g : X → Y} (hf : Hold f) (hg : LocallyLipschitz g) :
    Hold fun x => g (f x) := by
  intro t z hz
  obtain ⟨K, a, ha, U, u, fu⟩ := hf t z hz
  obtain ⟨L, V, v, gv⟩ := hg (f (t z))
  refine ⟨_, _, mul_pos one_pos ha, U ∩ (f ∘ t) ⁻¹' V,
    inter_mem u (((fu.continuousOn ha).continuousAt u) v),
    gv.holderOnWith.comp (fu.mono inter_subset_left) (fun _ h => h.2)⟩

lemma Lip.pairWith {f : S → X} {g : S → Y} (hf : Lip f) (hg : Lip g) :
    Lip fun x => (f x, g x) :=
  fun t => locallyLipschitzOn_iff_restrict.mpr ((hf t).restrict.prodMk (hg t).restrict)

lemma Lip.thenLocal {f : S → X} {g : X → Y} (hf : Lip f) (hg : LocallyLipschitz g) :
    Lip fun x => g (f x) :=
  fun t => locallyLipschitzOn_iff_restrict.mpr (hg.comp (hf t).restrict)

lemma Lip.frozen (a : X) : Lip fun _ : S => a :=
  fun _ => (LocallyLipschitz.const a).locallyLipschitzOn

lemma Hold.frozen (a : X) : Hold fun _ : S => a :=
  fun _ _ _ => ⟨0, 1, one_pos, univ, univ_mem, HolderWith.const.holderOnWith _⟩

end
variable {X : Type*} [MetricSpace X] [Space X]

lemma FieldRecovery.lyre : LocallyLipschitz fun p : (X × X) × I => chord p.1.1 p.1.2 p.2 := by
  rintro ⟨⟨x,y⟩, t⟩
  let K : ℝ≥0 := ⟨dist x y + 1, by positivity⟩
  refine ⟨1+K, {p | dist p.1.1 p.1.2 ≤ K}, ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · exact (continuous_fst.fst.dist continuous_fst.snd).continuousAt
      (ge_mem_nhds (lt_add_one _))
  · intro p _ q h
    refine (dist_triangle _ (chord q.1.1 q.1.2 p.2) _).trans ?_
    rw [NNReal.coe_add, NNReal.coe_one, add_mul, dist_chord_time, mul_comm (K : ℝ)]
    refine add_le_add ((dist_chord_le ..).trans ?_)
      (mul_le_mul (le_max_right ..) h dist_nonneg dist_nonneg)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (show _ ≤ dist p q from le_max_of_le_left (le_max_left ..))
        (sub_nonneg.mpr p.2.property.2))
      (mul_le_mul_of_nonneg_left (show _ ≤ dist p q from le_max_of_le_left (le_max_right ..))
        p.2.property.1)).trans_eq (by ring)

lemma FieldRecovery.chord_local {Z : Type*} [PseudoMetricSpace Z] {s : Set Z}
    {f g : Z → X} {t : Z → I} (hf : LocallyLipschitzOn s f)
    (hg : LocallyLipschitzOn s g) (ht : LocallyLipschitzOn s t) :
    LocallyLipschitzOn s fun x => chord (f x) (g x) (t x) :=
  locallyLipschitzOn_iff_restrict.mpr
    (FieldRecovery.lyre.comp ((hf.restrict.prodMk hg.restrict).prodMk ht.restrict))

variable {f g : S → X} {t : S → I}

lemma Hold.chord (hf : Hold f) (hg : Hold g) (ht : Hold t) :
    Hold (fun x => CAT.chord (f x) (g x) (t x)) :=
  ((hf.pairWith hg).pairWith ht).thenLocal FieldRecovery.lyre

lemma Hold.chord_fixed (hf : Hold f) (hg : Hold g) (t : I) :
    Hold (fun x => CAT.chord (f x) (g x) t) :=
  hf.chord hg (.frozen t)

lemma Lip.chord (hf : Lip f) (hg : Lip g) (ht : Lip t) :
    Lip (fun x => CAT.chord (f x) (g x) (t x)) :=
  ((hf.pairWith hg).pairWith ht).thenLocal FieldRecovery.lyre

lemma Lip.chord_fixed (hf : Lip f) (hg : Lip g) (t : I) :
    Lip (fun x => CAT.chord (f x) (g x) t) :=
  hf.chord hg (.frozen t)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
