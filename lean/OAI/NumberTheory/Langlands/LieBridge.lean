module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import OAI.NumberTheory.Langlands.LieAlg.Domain
import OAI.NumberTheory.Langlands.LieInstance
import OAI.GroupTheory.Langlands.LieCoord.LieRegularity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Bridge to manifold Lie groups

* Lie groups have no small subgroups; for compact groups this is an equivalence.
* Our exponential charts are compatible with any Lie group structure.

We use ordinary smooth real Lie groups (finite-dimensional models, no boundary).
-/

open Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

section Given

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H G] (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]

private lemma coord :
    ∃ C : LieCoord G E, ContMDiffAt I 𝓘(ℝ, E) ∞ C.read 1 ∧
      ContMDiffAt 𝓘(ℝ, E) I ∞ C.put 0 := by
  let e := extChartAt I (1 : G)
  let r g := e g - e 1
  let p x := e.symm (x + e 1)
  have dr : ContMDiffAt I 𝓘(ℝ, E) ∞ r 1 :=
    contMDiffAt_extChartAt.sub contMDiffAt_const
  have ds : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (0 + e 1) := by
    rw [zero_add]
    exact (contMDiffWithinAt_extChartAt_symm_target_self _).contMDiffAt
      (extChartAt_target_mem_nhds _)
  have dp : ContMDiffAt 𝓘(ℝ, E) I ∞ p 0 :=
    ds.comp (f := fun x ↦ x + e 1) 0 (contMDiffAt_id.add contMDiffAt_const)
  have r0 : r 1 = 0 := sub_self _
  have p0 : p 0 = 1 := by simp [p, e]
  have df : ContMDiffAt 𝓘(ℝ, E × E) I ∞ (p ∘ Prod.fst) 0 :=
    dp.comp (f := Prod.fst) 0 contDiffAt_fst.contMDiffAt
  have dg : ContMDiffAt 𝓘(ℝ, E × E) I ∞ (p ∘ Prod.snd) 0 :=
    dp.comp (f := Prod.snd) 0 contDiffAt_snd.contMDiffAt
  refine ⟨⟨r, p, r0, by simpa [r0] using dr.continuousAt.tendsto,
    by simpa [p0] using dp.continuousAt.tendsto, ?_, ?_, ?_, ?_⟩, dr, dp⟩
  · have t : Tendsto (fun x ↦ x + e 1) (𝓝 0) (𝓝 (e 1)) := by
      simpa using (@tendsto_id E (𝓝 0)).add_const (e 1)
    filter_upwards [t.eventually (extChartAt_target_mem_nhds (I := I) (1 : G))] with x hx
    simp [r, p, e.right_inv hx]
  · filter_upwards [extChartAt_source_mem_nhds (I := I) (1 : G)] with g hg
    simp [r, p, e.left_inv hg]
  · exact contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := r) 0 (by simpa [p0]) (df.mul dg))
  · exact contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (g := r) 0 (by simpa [p0]) (df.inv.mul dg))

include I in
public lemma IsLie.of_lieGroup : IsLie G := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  exact (coord (G := G) I).choose.isLie

include I in
public lemma IsCompactLie.of_lieGroup [CompactSpace G] : IsCompactLie G := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := IsLie.of_lieGroup (G := G) I
  exact IsLie.isCompactLie _

namespace LieAlg

variable [IsMatrixLie G]

private def expCoord : LieCoord G (LieAlg G) where
  read := log
  put := exp
  read_one := log_one
  tendsto_read := tendsto_log
  tendsto_put := tendsto_exp_zero
  read_put := eventually_log_exp
  put_read := eventually_exp_log
  smooth_mul := contDiffAt_bch.of_le le_top
  smooth_sub := by
    let f (p : LieAlg G × LieAlg G) := (-p.1, p.2)
    have h := contDiffAt_bch (G := G)
    rw [← show f 0 = 0 by simp [f]] at h
    simpa [Function.comp_def, f] using (h.of_le (show ∞ ≤ ω from le_top)).comp
      (f := f) 0 (contDiffAt_fst.neg.prodMk contDiffAt_snd)

variable [FiniteDimensional ℝ E]

public lemma contMDiffAt_exp_log :
    ContMDiffAt 𝓘(ℝ, LieAlg G) I ∞ (exp (G := G)) 0 ∧
    ContMDiffAt I 𝓘(ℝ, LieAlg G) ∞ log (1 : G) := by
  obtain ⟨C, hr, hp⟩ := coord (G := G) I
  let f := ContinuousMonoidHom.id G
  constructor
  · have d : ContDiffAt ℝ ∞ (C.read ∘ exp) 0 := expCoord.regular C f
    rw [← show (C.read ∘ exp) 0 = 0 by simp [C.read_one]] at hp
    exact (hp.comp _ d.contMDiffAt).congr_of_eventuallyEq
      ((tendsto_exp_zero.eventually C.put_read).mono fun _ h ↦ h.symm)
  · have d : ContDiffAt ℝ ∞ (log ∘ C.put) (C.read 1) := by
      rw [C.read_one]; exact C.regular expCoord f
    exact (d.contMDiffAt.comp _ hr).congr_of_eventuallyEq
      (C.put_read.mono fun _ h ↦ congrArg log h.symm)

public lemma contMDiffAt_iff_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : G → V} {g : G} :
    ContMDiffAt I 𝓘(ℝ, V) n f g ↔ ContDiffAt ℝ n (fun x ↦ f (g * exp x)) 0 := by
  obtain ⟨he, hl⟩ := contMDiffAt_exp_log (G := G) I
  constructor
  · intro hf
    have hf' : ContMDiffAt I 𝓘(ℝ, V) n f (g * exp 0) := by simpa
    exact contMDiffAt_iff_contDiffAt.mp (hf'.comp (f := fun x ↦ g * exp x) 0
      ((contMDiffAt_const.mul he).of_le hn))
  · intro hf
    rw [← show log (g⁻¹ * g) = 0 by simp] at hf
    have d : ContMDiffAt I 𝓘(ℝ, LieAlg G) ∞ (fun a ↦ log (g⁻¹ * a)) g :=
      ContMDiffAt.comp (g := log) g (by simpa) (contMDiffAt_const.mul contMDiffAt_id)
    apply (hf.contMDiffAt.comp g (d.of_le hn)).congr_of_eventuallyEq
    have t : Tendsto (fun a ↦ g⁻¹ * a) (𝓝 g) (𝓝 1) := by
      simpa using (@tendsto_id G (𝓝 g)).const_mul g⁻¹
    filter_upwards [t.eventually eventually_exp_log] with a ha
    simp [ha]

end LieAlg

end Given

namespace LieAlg

variable [IsMatrixLie G]

private lemma transition {U : Set (LieAlg G)} (H : ExpDomain U) (a b : G) (x : LieAlg G)
    (hx : b⁻¹ * (a * exp x) ∈ exp '' U) :
    ContDiffAt ℝ ω (fun z ↦ log (b⁻¹ * (a * exp z))) x := by
  obtain ⟨y, hy, e⟩ := hx
  let v z := log ((exp x)⁻¹ * exp z)
  have d : ContDiffAt ℝ ω (fun z ↦ log (exp y * exp z)) (v x) := by
    simpa [v] using H.lift y hy
  apply (d.comp (f := v) _ (contDiffAt_bch_left x)).congr_of_eventuallyEq
  have t : Tendsto (fun z ↦ (exp x)⁻¹ * exp z) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_exp.tendsto x).const_mul (exp x)⁻¹
  filter_upwards [t.eventually eventually_exp_log] with z hz
  simp [v, hz, e, mul_assoc]

private lemma center (a : G) : log (a⁻¹ * a) = 0 := by simp

omit [IsMatrixLie G] in
private lemma ad (a : G) : ContDiff ℝ ω (Ad a) :=
  (Ad a).toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff

private lemma mult (a b : G) :
    ContDiffAt ℝ ω (fun p : LieAlg G × LieAlg G ↦
      log ((a * b)⁻¹ * (a * exp p.1 * (b * exp p.2)))) 0 := by
  let f (p : LieAlg G × LieAlg G) := (Ad b⁻¹ p.1, p.2)
  have h := contDiffAt_bch (G := G)
  rw [← show f 0 = 0 by simp [f]] at h
  have d : ContDiff ℝ ω f := ((ad _).comp contDiff_fst).prodMk contDiff_snd
  simpa [Function.comp_def, f, exp_Ad, mul_assoc] using h.comp 0 d.contDiffAt

private lemma inversion (a : G) :
    ContDiffAt ℝ ω (fun x ↦ log (a⁻¹⁻¹ * (a * exp x)⁻¹)) 0 := by
  apply (ad a).contDiffAt.neg.congr_of_eventuallyEq
  have t : Tendsto (fun x ↦ -(Ad a x)) (𝓝 0) (𝓝 0) := by
    simpa using! (ad a).continuous.neg.tendsto 0
  filter_upwards [t.eventually eventually_log_exp] with x hx
  simpa [exp_Ad, mul_assoc] using hx

private def chart {U : Set (LieAlg G)} (H : ExpDomain U) (a : G) :
    OpenPartialHomeomorph G (LieAlg G) where
  toFun g := log (a⁻¹ * g)
  invFun x := a * exp x
  source := (a⁻¹ * ·) ⁻¹' (exp '' U)
  target := U
  map_source' := by
    rintro g ⟨x, hx, e⟩
    dsimp only at e
    rwa [← e, H.left hx]
  map_target' := fun _ hx ↦ ⟨_, hx, by simp⟩
  left_inv' := by
    intro g hg
    rw [(H.right _ hg).self_of_nhds, mul_inv_cancel_left]
  right_inv' := by
    intro x hx
    simpa using H.left hx
  open_source := H.isOpen_image.preimage (continuous_const.mul continuous_id)
  open_target := H.isOpen
  continuousOn_toFun := fun _ hg ↦
    ((H.continuousAt _ hg).comp (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  continuousOn_invFun := (continuous_const.mul continuous_exp).continuousOn

public lemma exists_analytic :
    ∃ _ : ChartedSpace (LieAlg G) G, LieGroup 𝓘(ℝ, LieAlg G) ω G := by
  obtain ⟨U, H⟩ := exists_expDomain G
  let I := 𝓘(ℝ, LieAlg G)
  let atlas : ChartedSpace (LieAlg G) G :=
    ⟨Set.range (chart H), chart H,
      fun a ↦ ⟨_, H.zero_mem, by simp⟩, fun _ ↦ Set.mem_range_self _⟩
  have manifold : IsManifold I ω G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ x hx
    exact (transition H a b x hx.1.2).contDiffWithinAt
  refine ⟨atlas, { toIsManifold := manifold, contMDiff_mul := ?_, contMDiff_inv := ?_ }⟩
  · rintro ⟨a, b⟩
    rw [contMDiffAt_iff, extChartAt_prod]
    refine ⟨continuous_mul.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
    change ContDiffAt ℝ ω _ (log (a⁻¹ * a), log (b⁻¹ * b))
    rw [center, center]
    exact mult a b
  · intro a
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
    change ContDiffAt ℝ ω _ (log (a⁻¹ * a))
    rw [center]
    exact inversion a

end LieAlg

/-- NSS captures exactly compact groups admitting Lie group structure:
indeed there is such structure with model space `LieAlg G`, and for the
converse with arbitrary model space see `IsLie.of_lieGroup`. -/
public theorem IsLie.iff_exists_lieGroup [IsTopologicalGroup G] [CompactSpace G] :
    IsLie G ↔ ∃ _ : ChartedSpace (LieAlg G) G, LieGroup 𝓘(ℝ, LieAlg G) ∞ G := by
  constructor
  · intro h
    have := IsLie.isCompactLie G
    obtain ⟨atlas, h⟩ := LieAlg.exists_analytic (G := G)
    exact ⟨atlas, inferInstance⟩
  · rintro ⟨_, _⟩
    exact IsLie.of_lieGroup 𝓘(ℝ, LieAlg G)

end OAI.NumberTheory.Langlands
