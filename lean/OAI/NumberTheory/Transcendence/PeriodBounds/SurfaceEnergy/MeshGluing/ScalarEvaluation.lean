module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Centers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamSwitch
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SubdivisionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.TriangleDoubles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScalarFaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds

/-!
# Scalar evaluation on two faces

For any ε, linear data, and coframes close enough to constant
(on each of the two faces, independently), we estimate the tariff
error by ε provided the recipe scale c is small enough and then the
sample resolution m large enough.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open WeakCalculus

class RealFillingValue : Prop where
  value {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {P : ι → Port S} (hp : Legal P)
      {a : ι → ℝ} {u : S → ℝ} (h : Filled P a u) :
    Solution P a u ∧ fee P a = total u

variable {m : ℕ}

private abbrev freckle (v : Panel m) : ℂ := v.map core
private abbrev span (m : ℕ) : ℝ := MetricMesh.step m / 8

private lemma freckles (m : ℕ) :
    (∀ v : Panel m, closedBall (freckle v) (span m) ⊆ interior patch) ∧
    Pairwise (fun v w : Panel m => span m ≤ dist (freckle v) (freckle w)) := by
  have h (v : Panel m) : closedBall (freckle v) (span m) ⊆ v.map '' interior patch := by
    rintro z hz
    obtain ⟨x,rfl⟩ := v.bijective.2 z
    refine ⟨x,closedBall_core (mem_closedBall.mpr ?_),rfl⟩
    rw [mem_closedBall, freckle, v.dist_map, span] at hz
    exact le_of_mul_le_mul_left (by linarith only [hz]) (step_pos m)
  refine ⟨fun v => (h v).trans v.mapsTo_interior.image_subset, fun v w ne => le_of_not_gt fun lt => ?_⟩
  obtain ⟨_,hx,e⟩ := h w (mem_closedBall.mpr lt.le)
  exact ne (Panel.eq_of_mem_interior hx core_mem e).1.symm

variable {b : Bool} {g : Cloth Bool}
attribute [local instance] Fresh.pure

private lemma compete [Green] [Weight] [MeshCosts.CuspComparison.{0}]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {p : Bool → ℂ → S} (hp : (Mesh.pair b).Realizes g p)
    {P : Bool × Panel m → Port S} (hP : Legal P)
    (l : ℂ → ℝ) (f : Bool → ℂ → ℝ)
    (lip : ∀ i, ∃ C, LipschitzOnWith C (f i) patch)
    (bdry : ∀ i, EqOn (f i) l (patch \ interior patch))
    (const : ∀ j, (P j).disk ⊆
      p j.1 '' {z | z ∈ patch ∧ f j.1 z = l (freckle j.2)})
    {u} (hu : Solution P (fun j => l (freckle j.2)) u) :
    total u ≤ ∑ i, energy (g i) (f i) patch := by
  let M := Mesh.pair b
  have fit : M.Fits f := by
    intro e he t ht
    rw [bdry _ ⟨M.side_mem _ ht,M.side_notMem_interior _ _⟩,
      bdry _ ⟨M.side_mem _ (one_sub_mem ht),M.side_notMem_interior _ _⟩]
    exact Mesh.fits_pair b l he _ ht
  obtain ⟨F,hF⟩ := hp.toPresents.desc fit
  choose C hC using lip
  obtain ⟨L,hL⟩ := (finite_range C).bddAbove
  have lip' : FaceLip L f := fun i => (hC i).weaken (hL (mem_range_self i))
  have light := Weight.light hp (lip'.congr fun i => (hF i).symm)
  refine (Green.minimum hP hu light (fun j x hx => ?_)).trans_eq ?_
  · obtain ⟨z,⟨hz,e⟩,rfl⟩ := const j hx
    exact (hF _ hz).trans e
  · rw [Weight.sum hp light, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => MeshCosts.energy_congr (hF i) _

class Glint : Prop where
  scalar {K A : ℝ} {R : ℝ → Formula}
      (hR : ∀ᶠ c in 𝓝[>] (0:ℝ), Recipe K A c (R c))
      (b : Bool) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε)
      {D : Set Op} (hd : IsCompact D) (hp : ∀ a ∈ D, 0 < a.det) :
    ∃ δ > (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ m in atTop,
      ∀ {g : Cloth Bool} {a : Bool → Op}, Tuned K g → (∀ i, a i ∈ D) →
        (∀ i, ∀ z ∈ patch, dist (g i z) (a i) ≤ δ) →
      ∀ l : Nib, ‖l‖ ≤ L →
        |bead (R c) b g l m - ∑ i, (volume.real patch * level (a i) l)| ≤ ε

theorem Glint.of_prerequisites [ScalarFaces] [Tracking.{0}] [Fresh] [RealFillingValue]
    [Green] [Scalar] [Weight] [MeshCosts.CuspComparison.{0}]
    [MeshCosts.ConformalMeshes] [MeshEnergyBounds] [Charge.{0}] : Glint where
  scalar {K A R} hR b L {ε} he {D} hd pos := by
    -- Choose c for the competitor error (small footprints).
    obtain ⟨δ,⟨hd,_⟩,est⟩ := ScalarFaces.estimate L (half_pos he) hd pos
    refine ⟨δ,hd,?_⟩
    have hA : 0 < A := by obtain ⟨_,h⟩ := hR.exists; linarith [h.eight]
    have out := shrinking hA
    filter_upwards [hR,out.eventually (ge_mem_nhds (by positivity : 0 < δ / 8))]
      with c recp small
    have w : 0 < Real.log 16 := recipe_width_pos
    obtain ⟨T,hT,track⟩ := Tracking.bound.{0} (Nat.card Bool * 6 * Mesh.multiplier) recp.one
      w recp.radius_pos
    -- Then m for tracking close enough to l.
    have lim : Tendsto (fun m => T * (L * MetricMesh.step m)) atTop (𝓝 0) := by
      simpa using (tendsto_step.const_mul (L:ℝ)).const_mul T
    filter_upwards [lim.eventually (ge_mem_nhds hd)] with m hm
    intro g a hg ha near l hl
    -- Realize both scales at once; express the bead as total energy there.
    let M := Mesh.pair b
    obtain ⟨S,_,_,_,p,hp⟩ := MeshCosts.ConformalMeshes.realize (Mesh.closed_pair b) hg.smooth
    have := hp.toPresents.compact
    obtain ⟨P,sits⟩ := (recp.pack _ (hg.refine m)).brew (hp.refine m)
    have tiny := recp.tiny (M.refine m) (hg.refine m)
    have hP : Legal P := (rig (hp.refine m).toPresents w sits).legal
    obtain ⟨u,hu⟩ := (PureSpace.rates hP).solve (fun j => l (freckle j.2))
    obtain ⟨sol,fee_eq⟩ := RealFillingValue.value hP hu
    rw [show bead (R c) b g l m = total u from
      (tariff_eq (hp.refine m) sits (fun j => l (freckle j.2))).trans fee_eq]
    have h (i) := est _ (ha i) (hg i).1 (near i) l hl
    rw [abs_sub_le_iff]
    constructor
    · have sr : 0 < span m := div_pos (step_pos _) (by norm_num)
      -- Competitor on each face fits together, and covers each hole.
      choose v lip bdry hole en using fun i => (h i).2 sr _ (freckles m).1 (freckles m).2
      rw [sub_le_iff_le_add']
      refine (compete hp hP l v lip bdry ?_ sol).trans ((Finset.sum_le_sum
        (fun i _ => en i)).trans_eq (by simp [Finset.sum_add_distrib]; ring))
      intro j x hx
      have hx' := (P j).disk_subset_add w.le hx
      rw [(sits j).collar] at hx'
      obtain ⟨z,hz,rfl⟩ := hx'
      refine ⟨j.2.map z, ⟨j.2.mapsTo (interior_subset ((sits j).patch_subset hz)),hole _ _ _ ?_⟩, rfl⟩
      rw [mem_closedBall, freckle, j.2.dist_map]
      exact (mul_le_mul_of_nonneg_left ((mem_closedBall.mp ((tiny j).outer hz)).trans small)
        (step_pos m).le).trans_eq (by unfold span; ring)
    · have lip : FaceLip L (fun _ : Bool => (l : ℂ → ℝ)) := fun _ =>
        (l.lipschitzWith.weaken (show ‖l‖₊ ≤ L from hl)).lipschitzOnWith
      have ref := hg.refine m
      -- Tracking across all of each face lets us use ScalarFaces below.
      have close (i : Bool) (z) (hz : z ∈ patch) : dist ((u ∘ p i) z) (l z) ≤ δ := by
        obtain ⟨v,w,hw,rfl⟩ := Panel.cover m hz
        refine (track (hp.refine m) ((M.joint M).refine m).bounded ref.bound sits
          (fun j => Or.inl (tiny j).inner) ((faceLip_loom m).mpr lip)
          ((Mesh.fits_pair b _).loom m) (u := u) ?_ (i,v) _ hw).trans ?_
        · convert hu using 1; ext j
          rw [(tiny j).heart]; rfl
        · rwa [NNReal.coe_mul, Real.coe_toNNReal _ (step_pos _).le]
      have light := Scalar.light sol.lip
      rw [Weight.sum hp light, tsum_fintype, sub_le_iff_le_add']
      refine (Finset.sum_le_sum (fun i _ => (h i).1 _
        (hu.continuous.comp_continuousOn (hp.continuous i))
        (Weight.locLip hp sol.lip i)
        (Weight.integrable hp light i) (close i))).trans_eq ?_
      simp [Finset.sum_add_distrib]; ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
