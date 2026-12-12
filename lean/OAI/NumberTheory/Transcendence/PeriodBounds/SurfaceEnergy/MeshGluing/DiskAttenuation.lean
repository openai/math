module

public import OAI.Analysis.Harmonic.Composition
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnulusEstimates
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Disk attenuation via two sheets

Auxiliary for the gluing estimate (diameter variant). A nonnegative
subharmonic bounded by M on a disk, vanishing on a path out from the
center, is bounded by 7/8 M on a smaller disk. Split in two on the
square-root cover.

Uses Mathlib lifting, previous Subharmonic, and HodgeBounds.Ray's local Harnack
estimate directly. For ball zero set instead of path, see also
FieldRecovery.Shield (`disk_gain`, precise radius dependence there).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open OAI.Analysis.Harmonic Set Filter Metric MeasureTheory
open scoped Topology unitInterval

namespace DiskAttenuation

-- Continue from initial slit pole outside the disk.
private theorem split (s : Set ℂ) (γ : C(I, ℂ)) (e : γ 1 = 0)
    (bound : ∀ z ∈ s, ‖z‖ < ‖γ 0‖)
    (away : ∀ z ∈ s, ∀ t, z ≠ γ t) :
    ∃ b : ℂ → ℂ, ContinuousOn b s ∧ ∀ z ∈ s, b z ^ 2 = z := by
  obtain emp | ⟨z,hz⟩ := s.eq_empty_or_nonempty
  · exact ⟨0,continuousOn_const, by simp [emp]⟩
  let U := ball (0:ℂ) ‖γ 0‖
  have sub : s ⊆ U := fun x hx => mem_ball_zero_iff.mpr (bound x hx)
  have := (convex_ball ..).contractibleSpace (show U.Nonempty from ⟨z,sub hz⟩)
  have sc : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨g,cg,root⟩ := Complex.exists_continuousOn_pow_eq sc isOpen_ball
    (g := fun x => x - γ 0) (by fun_prop)
    (by
      rintro ⟨x,hx,eq⟩
      exact (mem_ball_zero_iff.mp hx).ne (congrArg _ (sub_eq_zero.mp eq)))
    (by decide : 2 ≠ 0)
  let Y := ({0}ᶜ : Set ℂ)
  let E : Set ℂ := (fun w => w ^ 2) ⁻¹' Y
  let H : C(I × s, Y) := ⟨fun (t,z) => ⟨z - γ t,
    sub_ne_zero.mpr (away z z.property t)⟩, by fun_prop⟩
  let f : C(s, E) := ⟨fun z => ⟨g z, show g z ^ 2 ∈ Y from (root z).symm ▸
    (show (z:ℂ) - γ 0 ∈ Y from (H (0,z)).property)⟩,
    (continuousOn_iff_continuous_domRestrict.mp (cg.mono sub)).subtype_mk _⟩
  have cov := (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).isCoveringMap_restrictPreimage Y
  let L := cov.liftHomotopy H f (fun z => Subtype.ext (root z).symm)
  obtain ⟨b,hb⟩ := Subtype.val_injective.surjective_comp_right
    (fun z => (L (1,z) : ℂ))
  refine ⟨b,continuousOn_iff_continuous_domRestrict.mpr ?_,fun x hx => ?_⟩
  · exact (show Continuous (fun z => (L (1,z) : ℂ)) by fun_prop).congr (congrFun hb.symm)
  · have eq : b x = _ := congrFun hb ⟨x,hx⟩
    have lift : (L (1,⟨x,hx⟩) : ℂ)^2 = x - γ 1 :=
      congrArg (Subtype.val (p := (· ∈ Y))) (congrFun (cov.liftHomotopy_lifts ..) _)
    rw [eq,lift,e,sub_zero]

private theorem antipode {r M : ℝ} (pr : 0 < r)
    {f : ℂ → ℝ} (hf : Subharmonic f (closedBall 0 r))
    (lo : ∀ z ∈ closedBall 0 r, 0 ≤ f z)
    (hi : ∀ z ∈ closedBall 0 r, f z + f (-z) ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ r/4) :
    f w ≤ 7/8 * M := by
  let g := poisson f 0 r
  have nw : w ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr (hw.trans (by linarith only [pr]))
  have cg := OAI.Analysis.Harmonic.poisson.continuousOn (hf.continuousOn.mono sphere_subset_closedBall)
  have harm := OAI.Analysis.Harmonic.poisson.harmonic (hf.continuousOn.mono sphere_subset_closedBall)
  have p : Subharmonic g (closedBall 0 r) :=
    Subharmonic.harmonic cg (by rwa [interior_closedBall _ pr.ne'])
  have n : Subharmonic (-g) (closedBall 0 r) :=
    Subharmonic.harmonic cg.neg (by rw [interior_closedBall _ pr.ne']; exact harm.neg)
  have good : ∀ z ∈ closedBall 0 r, g z + g (-z) ≤ M := by
    refine (p.add (p.comp_analytic (φ := (- ·)) (fun _ _ => analyticAt_id.neg)
      (fun z hz => by simpa [mem_closedBall_zero_iff] using hz))).le_const_closedBall pr ?_
    intro z hz
    unfold g
    have hz' : -z ∈ sphere 0 r := by simpa [mem_sphere] using hz
    simp only [Function.comp_apply, OAI.Analysis.Harmonic.poisson.of_sphere hz, OAI.Analysis.Harmonic.poisson.of_sphere hz']
    exact hi z (sphere_subset_closedBall hz)
  let k : ℂ → ℝ := fun z => M - g z
  have slim : closedBall w (r/2) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith only [hw,pr])
  have high : k 0 ≤ 4 * k w := by
    refine HodgeBounds.AnnularComparison.local_harnack (half_pos pr) ((Subharmonic.const _).add (n.mono slim)) ?_ ?_
      (by rw [dist_zero_left]; linarith only [hw])
    · exact ((p.mono slim).add_const (-M)).congr (by intro _ _; simp only [Pi.neg_apply]; ring)
    · intro z hz
      have ht := slim (sphere_subset_closedBall hz)
      have hm : -z ∈ closedBall 0 r := by simpa [mem_closedBall_zero_iff] using ht
      have ok : 0 ≤ g (-z) := (lo _ hm).trans (hf.le_poisson pr _ hm)
      exact sub_nonneg.mpr ((le_add_of_nonneg_right ok).trans (good _ ht))
  have v := good 0 (mem_closedBall_self pr.le)
  rw [neg_zero] at v
  unfold k at high
  exact (hf.le_poisson pr w nw).trans (by change g w ≤ _; linarith only [v,high])

/-- Slit gain on a disk. f is nonnegative subharmonic and low
along a slit from 0 to outside this disk. Only need f on disk. -/
public theorem gain {r M : ℝ} (pr : 0 < r)
    {f : ℂ → ℝ} (hf : Subharmonic f (closedBall 0 r))
    (lo : ∀ z ∈ closedBall 0 r, 0 ≤ f z)
    (hi : ∀ z ∈ closedBall 0 r, f z ≤ M)
    (γ : C(I, ℂ)) (start : r < ‖γ 0‖) (finish : γ 1 = 0)
    (zero : ∀ t, γ t ∈ closedBall 0 r → f (γ t) = 0) :
    ∀ z ∈ closedBall (0:ℂ) (r/16), f z ≤ 7/8 * M := by
  classical
  have m0 := (lo _ (mem_closedBall_self pr.le)).trans (hi _ (mem_closedBall_self pr.le))
  have f0 : f 0 = 0 := finish ▸ zero 1 (finish.symm ▸ mem_closedBall_self pr.le)
  let s := {z ∈ closedBall 0 r | f z ≠ 0}
  obtain ⟨b, cb, sq⟩ := split s γ finish
    (fun _ hz => (mem_closedBall_zero_iff.mp hz.1).trans_lt start)
    (by rintro _ ⟨hz, nz⟩ t rfl; exact nz (zero t hz))
  let D := closedBall (0:ℂ) (√r)
  have maps : MapsTo (fun w : ℂ => w^2) D (closedBall 0 r) := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_pow, ← Real.le_sqrt (norm_nonneg _) pr.le]
    exact mem_closedBall_zero_iff.mp hw
  let F w := f (w^2)
  let G w := if b (w^2) = w then F w else 0
  have pF : Subharmonic F D := hf.comp_analytic (fun _ _ => analyticAt_id.pow _) maps
  have sandwich w (hw : w ∈ D) : G w ∈ Icc 0 (F w) := by
    have h : 0 ≤ F w := lo _ (maps hw)
    unfold G
    split
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, h⟩
  have splitG w (hw : w ∈ D) (ne : F w ≠ 0) :
      G =ᶠ[𝓝[D] w] F ∨ G =ᶠ[𝓝[D] w] 0 := by
    have pos : w ≠ 0 := by rintro rfl; simp [F, f0] at ne
    have ti := tendsto_nhdsWithin_of_tendsto_nhds (s := D)
      (@tendsto_id ℂ (𝓝 w))
    have ts := (pF.continuousOn w hw).tendsto.eventually_ne ne
    have ev : ∀ᶠ v in 𝓝[D] w, v^2 ∈ s :=
      (eventually_mem_nhdsWithin.and ts).mono fun v h => ⟨maps h.1, h.2⟩
    have tb : Tendsto (fun v => b (v^2)) (𝓝[D] w) (𝓝 (b (w^2))) :=
      (cb _ ⟨maps hw, ne⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ti.pow 2, ev⟩)
    by_cases h : b (w^2) = w
    · left
      have ng : b (w^2) ≠ -w := by rw [h, ne_eq, eq_comm, neg_eq_self]; exact pos
      filter_upwards [ev, (tb.sub ti.neg).eventually_ne (sub_ne_zero.mpr ng)] with v hv ngv
      exact ite_eq_left ((sq_eq_sq_iff_eq_or_eq_neg.mp (sq _ hv)).resolve_right (sub_ne_zero.mp ngv))
    right
    filter_upwards [(tb.sub ti).eventually_ne (sub_ne_zero.mpr h)] with v hv
    exact ite_eq_right (sub_ne_zero.mp hv)

  have pG : Subharmonic G D := by
    refine Subharmonic.of_support (fun w hw => ?_) ?_
    · by_cases nz : F w ≠ 0
      · rcases splitG w hw nz with h | h
        · exact (pF.continuousOn w hw).congr_of_eventuallyEq h
            (h.self_of_nhdsWithin hw)
        · exact continuousWithinAt_const.congr_of_eventuallyEq h
            (h.self_of_nhdsWithin hw)
      push Not at nz
      have : G w = 0 := by simp [G, nz]
      rw [ContinuousWithinAt,this]
      exact squeeze_zero' (eventually_mem_nhdsWithin.mono fun v hv => (sandwich v hv).1)
        (eventually_mem_nhdsWithin.mono fun v hv => (sandwich v hv).2)
        (nz ▸ (pF.continuousOn w hw).tendsto)
    · intro w hw
      have hin := interior_subset hw
      have mem := mem_interior_iff_mem_nhds.mp hw
      by_cases z : G w ≤ 0
      · exact ⟨_,mem,_,Subharmonic.const _,z,fun _ hv => (sandwich _ hv).1⟩
      have small := (sandwich w hin).2
      have sg := splitG w hin (((not_le.mp z).trans_le small).ne')
      rw [nhdsWithin_eq_nhds.mpr mem] at sg
      have eq := sg.resolve_right (fun h => z h.self_of_nhds.le)
      exact ⟨_, inter_mem mem eq, F, pF.mono inter_subset_left, small,
        fun _ hv => Eq.ge hv.2⟩

  intro z hz
  by_cases nz : f z = 0
  · rw [nz]; positivity
  have inS : z ∈ s := ⟨closedBall_subset_closedBall (by linarith only [pr]) hz, nz⟩
  have reach : ‖b z‖ ≤ √r / 4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), div_pow, Real.sq_sqrt pr.le,
      ← norm_pow, sq z inS]
    norm_num
    exact mem_closedBall_zero_iff.mp hz
  rw [show f z = G (b z) by simp [G, sq z inS, F]]
  refine antipode (by positivity) pG (fun _ hw => (sandwich _ hw).1) ?_ reach
  intro w hw
  have up := hi _ (maps hw)
  simp only [G, F, neg_sq]
  split <;> split
  · rename_i h k
    have zero : w = 0 := neg_eq_self.mp (k.symm.trans h)
    simp [zero, f0, m0]
  · exact (add_zero ..).trans_le up
  · exact (zero_add ..).trans_le up
  · simpa using m0

end DiskAttenuation
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
