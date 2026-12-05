module

public import OAI.Yamabe.Manifolds.MatrixHom
public import OAI.Yamabe.Manifolds.Lie.Basic
import OAI.Yamabe.Monopole.NearestPoint
import OAI.Yamabe.Manifolds.MatrixOrthogonalization

namespace OAI

/-!
# Matrix tube

For a faithful orthogonal representation of a compact Lie group, we
produce a smooth retraction from a neighborhood of the group in the
matrix algebra. Equivariance includes orthogonal normalizers.

We choose an auxiliary Euclidean metric on the matrix algebra invariant
under linear isometries (for the operator norm), and apply the compact
orbit tube theorem. This approach also works in a general finite-dimensional
normed space with an isometric representation.
-/

noncomputable section
namespace Yamabe.Manifolds
open Function Set Filter Topology Metric Monopole.NormalTube
open scoped Yamabe.NormedInstances

namespace LinearTube

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact isometric invariance: inclusion implies equality. -/
public theorem image_eq_of_isometry {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → X} (hf : Isometry f) (hm : MapsTo f s s) :
    f '' s = s := by
  refine Subset.antisymm hm.image_subset ?_
  intro x hx
  rw [← (hs.image hf.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, _, u, hu, ht⟩ := hs.tendsto_subseq (fun n => hm.iterate n hx)
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  have hd := hn n le_rfl (n+1) (Nat.le_succ n)
  change dist (f^[u n] x) (f^[u (n+1)] x) < ε at hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hu (Nat.lt_succ_self n))
  have hi (m : ℕ) : Isometry (f^[m]) := by
    induction m with
    | zero => exact isometry_id
    | succ _ ih => exact ih.comp hf
  rw [hk, Nat.add_assoc, iterate_add_apply, (hi _).dist_eq,
    iterate_succ_apply'] at hd
  exact ⟨_, ⟨_, hm.iterate k hx, rfl⟩, hd⟩

private theorem thick {X : Type*} [MetricSpace X] {s : Set X} {f : X → X}
    (hf : Isometry f) (hm : MapsTo f s s) (r : ℝ) :
    MapsTo f (thickening r s) (thickening r s) := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hx
  exact mem_thickening_iff.mpr ⟨_,hm hy, (hf.dist_eq x y).trans_lt hd⟩

private theorem euclidean : ∃ e : E ≃L[ℝ] (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
    ∀ (a : E ≃ₗᵢ[ℝ] E) x, ‖e (a x)‖ = ‖e x‖ := by
  let i : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) := ⟨⟨fun a => a, rfl⟩, fun _ _ => rfl⟩
  let : IsTopologicalGroup (E ≃ₗᵢ[ℝ] E) := {
    continuous_inv := isometry_isom_symm.continuous
    continuous_mul := isometry_isom.isEmbedding.continuous_iff.mpr
      ((continuous_isom.comp continuous_fst).mul (continuous_isom.comp continuous_snd))
  }
  exact invariant_equiv i continuous_isom (by simp)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem isometry_change (e : E ≃L[ℝ] F) (a : E ≃ₗᵢ[ℝ] E)
    (he : ∀ x, ‖e (a x)‖ = ‖e x‖) :
    Isometry (fun y => e (a (e.symm y))) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, ← map_sub, ← map_sub, he, map_sub, e.apply_symm_apply,
      e.apply_symm_apply, ← dist_eq_norm]

omit [FiniteDimensional ℝ E] [CompactSpace G] in
private theorem transported (A : G →* (E ≃ₗᵢ[ℝ] E))
    (hA : Smooth ⊤ (fun g => (A g : E →L[ℝ] E)))
    (e : E ≃L[ℝ] F) (he : ∀ (a : E ≃ₗᵢ[ℝ] E) x, ‖e (a x)‖ = ‖e x‖) :
    ∃ R : Representation G (Lie G) F, R.exp = Lie.exp G ∧
      ∀ g x, R.act g (e x) = e (A g x) := by
  let B : G →* (F →L[ℝ] F) := {
    toFun g := e.arrowCongr e (A g)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
  }
  have hB : Smooth ⊤ B := (Smooth.of_contDiff (e.arrowCongr e).contDiff).comp hA
  refine ⟨{
    act := B
    exp := Lie.exp G
    isometry := fun g => isometry_change e (A g) (he _)
    continuous := hB.continuous
    smooth := (hB.comp (Lie.smooth_exp G)).contDiff
    exp_add_smul := Lie.exp_add_smul G
    exp_open := (Lie.map_exp_nhds G).ge
  }, rfl, fun g x => ?_⟩
  change e (A g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

variable [FiniteDimensional ℝ F]

private theorem local_retract (R : Representation G (Lie G) F) (hR : R.exp = Lie.exp G) (v : F)
    (hv : Injective (fun g => R.act g v)) :
    ∃ p : F → G, (∀ g, p (R.act g v) = g) ∧
      R.orbit v ⊆ interior {y | SmoothAt ⊤ p y ∧ HasUniqueNearestPoint (R.orbit v) y ∧
        R.act (p y) v = nearestPoint (R.orbit v) y} := by
  let p : F → G := fun y => invFun (fun g => R.act g v) (nearestPoint (R.orbit v) y)
  refine ⟨p, fun g => ?_, ?_⟩
  · unfold p
    rw [nearestPoint_eq_self (R.act_mem_orbit g v)]
    exact leftInverse_invFun hv g
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨a, -, ha⟩ := R.tube (R.act g v)
  rw [R.orbit_eq (R.act_mem_orbit g v), hR] at ha
  have hp : p =ᶠ[𝓝 (R.act g v)] fun y => Lie.exp G (a y) * g := by
    filter_upwards [ha] with y hy
    unfold p
    rw [hy.2.2.1, ← R.act_mul]
    exact leftInverse_invFun hv _
  have sa : SmoothAt ⊤ p (R.act g v) :=
    (((Lie.smooth_exp G).comp_smoothAt (.of_eventually_contDiffAt (ha.mono fun _ h => h.1))).gmul
      smoothAt_const).congr_of_eventuallyEq hp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ha, hp, sa.eventually] with y hy hp hs
  refine ⟨hs, hy.2.1, ?_⟩
  rw [hp, hy.2.2.1, R.act_mul]

/-- Tube about a free compact orbit, equivariant under all linear isometries
preserving it. -/
public theorem retract (A : G →* (E ≃ₗᵢ[ℝ] E))
    (hA : Smooth ⊤ (fun g => (A g : E →L[ℝ] E)))
    (orbit : G → E) (base : E) (ho : ∀ g, A g base = orbit g)
    (hi : Injective orbit) :
    ∃ r > 0, ∃ p : E → G, LeftInverse p orbit ∧
      ∀ x ∈ thickening r (range orbit), SmoothAt ⊤ p x ∧
        ∀ a : E ≃ₗᵢ[ℝ] E, MapsTo a (range orbit) (range orbit) →
          a x ∈ thickening r (range orbit) ∧ orbit (p (a x)) = a (orbit (p x)) := by
  obtain ⟨e, he⟩ := euclidean (E := E)
  obtain ⟨R, hR, hact⟩ := transported A hA e he
  let v := e base
  have image (g) : R.act g v = e (orbit g) := (hact g base).trans (congrArg e (ho g))
  have hinj : Injective (fun g => R.act g v) := by
    simp_rw [image]; exact e.injective.comp hi
  have orb : e '' range orbit = R.orbit v := by
    rw [← range_comp]
    unfold Representation.orbit
    simp_rw [image]
    rfl
  have hc : IsCompact (range orbit) :=
    e.toHomeomorph.isEmbedding.isCompact_iff.mpr (orb.symm ▸ R.isCompact_orbit v)
  obtain ⟨p, hp, h⟩ := local_retract R hR v hinj
  rw [← orb] at h
  obtain ⟨r,hr,hsub⟩ := hc.exists_thickening_subset_open
    (isOpen_interior.preimage e.continuous) (image_subset_iff.mp h)
  rw [orb] at hsub
  have hgood (x : E) (hx : x ∈ thickening r (range orbit)) :
      SmoothAt ⊤ p (e x) ∧ HasUniqueNearestPoint (R.orbit v) (e x) ∧
      e (orbit (p (e x))) = nearestPoint (R.orbit v) (e x) := by
    rw [← image]
    have hh := interior_subset (mem_preimage.mp (hsub hx))
    exact hh
  refine ⟨r, hr, p ∘ e, fun g => by rw [comp_apply, ← image, hp], fun x hx => ?_⟩
  obtain ⟨hs,hg,hf⟩ := hgood x hx
  refine ⟨hs.comp (.of_contDiff e.contDiff), fun a ha => ?_⟩
  have hy := thick a.isometry ha r hx
  have ih := isometry_change e a (he a)
  have mh : MapsTo (fun y => e (a (e.symm y))) (R.orbit v) (R.orbit v) := by
    rw [← orb]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ha hz, by simp only [e.symm_apply_apply]⟩
  have eqn := hg.map_nearestPoint ih (image_eq_of_isometry (R.isCompact_orbit v) ih mh)
  rw [e.symm_apply_apply, ← (hgood _ hy).2.2, ← hf, e.symm_apply_apply] at eqn
  exact ⟨hy,e.injective eqn⟩

end LinearTube

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace MatrixTube

local notation "O" => E ≃ₗᵢ[ℝ] E
local notation "M" => E →L[ℝ] E

private def twoSidedAction (a b : O) : M ≃ₗᵢ[ℝ] M where
  __ := b.symm.toContinuousLinearEquiv.arrowCongr a.toContinuousLinearEquiv
  norm_map' x := by
    change ‖(a : M) * x * (b : M)‖ = _
    simp

variable (ρ : G →G (E ≃ₗᵢ[ℝ] E))

private def leftAction : G →* (M ≃ₗᵢ[ℝ] M) where
  toFun g := twoSidedAction (ρ g) 1
  map_one' := by rw [map_one]; ext; rfl
  map_mul' g h := by rw [map_mul]; ext; rfl

omit [LieGroup G] [CompactSpace G] [FiniteDimensional ℝ E] in
private theorem smooth_leftAction : Smooth ⊤ (fun g => (leftAction ρ g : M →L[ℝ] M)) :=
  (Smooth.of_contDiff (ContinuousLinearMap.mul ℝ M).contDiff).comp ρ.smooth_matrix

omit [LieGroup G] [CompactSpace G] [FiniteDimensional ℝ E] in
private theorem preserves_lr (a b : O) (h : ∀ g, a * ρ g * b ∈ range ρ) :
    MapsTo (twoSidedAction a b) (range ρ.matrix) (range ρ.matrix) := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨k,hk⟩ := h g
  exact ⟨k, congrArg (fun p : O => (p : M)) hk⟩

private theorem exists_tube (hinj : Injective ρ) : Nonempty (MatrixTube ρ) := by
  obtain ⟨r,hr,p,hp,h⟩ := LinearTube.retract (leftAction ρ) (smooth_leftAction ρ)
    ρ.matrix 1 (fun _ => by ext; rfl) (SmoothGroupHom.matrix_injective hinj)
  exact ⟨{
    radius := r
    pos := hr
    proj := p
    smooth hx := (h _ hx).1
    left_inv := hp
    preserves a b hs _ hx := ((h _ hx).2 (twoSidedAction a b) (preserves_lr ρ a b hs)).1
    equivariant a b hs _ hx :=
      injective_isom ((h _ hx).2 (twoSidedAction a b) (preserves_lr ρ a b hs)).2
  }⟩

/-- Equivariant smooth projection back to the group. -/
public def ofInjective (hinj : Injective ρ) : MatrixTube ρ :=
  Classical.choice (exists_tube ρ hinj)

end MatrixTube

/-- Equivariant projection for the chosen faithful matrix representation. -/
public def FaithfulMatrixRep.tube (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    [LieGroup G] [CompactSpace G] [FaithfulMatrixRep G] : MatrixTube (FaithfulMatrixRep.rep G) :=
  MatrixTube.ofInjective _ FaithfulMatrixRep.injective

variable {X : Type*} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {f : X → G} {s : Set X} {x : X}

public theorem SmoothGroupHom.smoothWithin_iff_matrix (ρ : G →G (E ≃ₗᵢ[ℝ] E)) (hi : Injective ρ) :
    SmoothWithin n f s x ↔ SmoothWithin n (fun y => ρ.matrix (f y)) s x := by
  refine ⟨ρ.smoothWithin_matrix, fun h => ?_⟩
  let t := MatrixTube.ofInjective ρ hi
  exact (((t.smooth (t.matrix_mem (f x))).of_le le_top).comp_smoothWithin (f := fun y => ρ.matrix (f y)) h).congr_of_insert
    (fun y _ => (t.left_inv (f y)).symm)

public theorem FaithfulMatrixRep.smoothWithin_iff_mat [FaithfulMatrixRep G] :
    SmoothWithin n f s x ↔ SmoothWithin n (fun y => FaithfulMatrixRep.mat G (f y)) s x :=
  (FaithfulMatrixRep.rep G).smoothWithin_iff_matrix FaithfulMatrixRep.injective

end Yamabe.Manifolds

end

end OAI
