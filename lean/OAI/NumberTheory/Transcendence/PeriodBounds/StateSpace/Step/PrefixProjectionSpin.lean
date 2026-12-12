module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionCopyNumber
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull

/-!
# Spins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : Lights ι}

lemma ray_rotate (hr : NaturalPrefixActions r) {n G} (h : G ∈ r n) :
    star G * G = 1 := by
  obtain ⟨_,_,_,g,rfl⟩ := lights_valid hr
  exact g.light_ortho h

open Matrix in
lemma ray_det (hr : NaturalPrefixActions r) {n G} (h : G ∈ r n) : |G.det| = 1 :=
  -- Mesh.Yaw orth_det
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary
    (mem_unitaryGroup_iff'.mpr (ray_rotate hr h)))

lemma ray_nz (hr : NaturalPrefixActions r) {n G} (h : G ∈ r n) : G.det ≠ 0 :=
  nz (ray_rotate hr h)

lemma ray_one (hr : NaturalPrefixActions r) (n) : 1 ∈ r n := by
  obtain ⟨_,_,_,g,rfl⟩ := lights_valid hr
  exact g.light_one n

lemma ray_bit (hr : NaturalPrefixActions r) {n G} (e) (h : G ∈ r n) :
    addBit e G ∈ r (n+1) := by
  obtain ⟨_,_,_,g,rfl⟩ := lights_valid hr
  exact g.bit e h

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [FoldFacts]

lemma fixed_anti (hr : NaturalPrefixActions r) :
    Antitone (fixedSet (A := A) (t := t) r) := by
  refine antitone_nat_of_succ_le (fun n x hx G h => ?_)
  rw [← spin_longer 0 n (ray_det hr h)]
  exact hx _ (ray_bit hr _ h)

lemma fixed_spin (hr : NaturalPrefixActions r) {x : StateSpace A t ι} (hx : ∀ n, x ∈ fixedSet r n)
    (j : ℕ) {n G} (h : G ∈ r n) : spin j n G x = x := by
  induction j generalizing n with
  | zero => exact hx _ _ h
  | succ j ih =>
    rw [← spin_earlier _ _ (ray_det hr h)]
    exact ih (ray_bit hr _ h)

variable [ActionFacts] (j : ℕ) {n : ℕ}
  {G H : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ}

lemma spin_one (x : StateSpace A t ι) : spin j n 1 x = x := by rw [spin, act_one, fold_spread]

lemma spin_mul (h : G.det ≠ 0) (h' : H.det ≠ 0) (x : StateSpace A t ι) :
    spin j n (G*H) x = spin j n G (spin j n H x) := by
  rw [spin, spin, spin, act_mul h h', spread_fold]

lemma ray_length (hr : NaturalPrefixActions r) (h : G ∈ r n) {x : StateSpace A t ι} (hx : x.Localized) :
    (spin j n G x).length = x.length := by
  have k := ray_nz hr h
  have l : (x.spread j n).Localized := by rw [← localized_fold_iff j, fold_spread]; exact hx
  rw [spin, length_fold _ _ (localized_act l k), length_act l k, Real.norm_eq_abs,
      ray_det hr h, Real.log_one, mul_zero, sub_zero, ← length_fold j n l, fold_spread]

lemma isometry_spin (h : G.det ≠ 0) : Isometry (spin j n G : StateSpace A t ι → _) :=
  Isometry.of_dist_eq fun x y => by
    rw [spin, spin, dist_fold, (isometry_act h).dist_eq, ← dist_fold j, fold_spread, fold_spread]

lemma wMap_spin (h : G.det ≠ 0) : WMap (spin j n G : StateSpace A t ι → _) :=
  (wMap_fold j n).comp ((wMap_act h).comp (wMap_spread j n))

lemma disk_fixed (hr : NaturalPrefixActions r) (n) :
    DiskClosed (fixedSet (A := A) (t := t) r n) := by
  refine DiskClosed.all fun G => DiskClosed.all fun h => ?_
  have i := isometry_spin (A := A) (t := t) 0 (ray_nz hr h)
  exact ⟨isClosed_eq i.continuous continuous_id', Geoconvex.fixed i.lipschitzWith,
    fun u hu => (wMap_spin 0 (ray_nz hr h)).map u u hu⟩

lemma continuousAt_spin (x : StateSpace A t ι) (h : G.det ≠ 0) :
    ContinuousAt (fun G => spin j n G x) G :=
  (wMap_fold j n).continuous.continuousAt.comp
    ((continuousAt_act (G, x.spread j n) h).comp
      (f := fun G => (G,x.spread j n)) (continuousAt_id.prodMk_nhds continuousAt_const))

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
