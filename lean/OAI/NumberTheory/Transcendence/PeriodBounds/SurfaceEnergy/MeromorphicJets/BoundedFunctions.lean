module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LineNorms
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Banach algebra of bounded holomorphic functions for immersion arguments

Exterior and error spaces will be instances via this. Compare Geo.An.Weierstrass
for the version on a disk and with continuous extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Pocket algebra. Functions on the whole space; outside the open set,
the values are unimportant but still included in the sup. -/
def pond (u : Set S) : Subalgebra ℂ (Pool S) where
  carrier := {f | ∀ x ∈ interior u, HolAt f x}
  add_mem' := fun hf hg x hx => (hf x hx).add (hg x hx)
  mul_mem' := fun hf hg x hx => (hf x hx).mul (hg x hx)
  algebraMap_mem' := fun _ _ _ => hol_const

abbrev BoundedFunctions (u : Set S) := ↥(pond u)

variable {u v : Set S} {x : S} {z : ℂ}

namespace BoundedFunctions

/-- Unwrap. -/
def tap (f : BoundedFunctions u) : S → ℂ := f.val

lemma bound (f : BoundedFunctions u) (x : S) : ‖tap f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by simp) f.val x

def ev (x : S) : BoundedFunctions u →L[ℂ] ℂ :=
  (lp.evalCLM _ _ _ x).comp (pond u).toSubmodule.subtypeL

lemma hol (f : BoundedFunctions u) (hu : IsOpen u) (hx : x ∈ u) : HolAt (tap f) x :=
  f.property _ (by rwa [hu.interior_eq])

def incl (h : v ⊆ u) : BoundedFunctions u →L[ℂ] BoundedFunctions v :=
  Submodule.inclusion (p := (pond u).toSubmodule) (p' := (pond v).toSubmodule)
    (fun _ hf x hx => hf x (interior_mono h hx)) |>.mkContinuous 1 (fun _ => by rw [one_mul];exact le_rfl)

variable [IsSurface S] {g : S → ℂ} {c : Tile S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
lemma uniform {ι : Type*} {l : Filter ι} {F : ι → Pool S} {f : Pool S}
    (h : Tendsto F l (𝓝 f)) :
    TendstoUniformly (fun i => (F i : S → ℂ)) f l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [h (ball_mem_nhds f he)] with i hi x
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) (F i-f) x) (by rwa [← dist_eq_norm])

instance closed (u : Set S) : IsClosed (pond u : Set (Pool S)) := by
  rw [isClosed_iff_forall_filter]
  intro f l ne hl ht x hx
  let c := Tile.here x
  have hx' : x ∈ c.target := Tile.mem_here x
  let U := c.source ∩ c ⁻¹' interior u
  have ho : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_interior
  have hx'' : c.symm x ∈ U :=
    ⟨c.map_target hx', by simpa [c.right_inv hx']⟩
  have hu : TendstoUniformlyOn (fun g : Pool S => g ∘ c) (f ∘ c) l U :=
    ((uniform (tendsto_id'.mpr ht)).comp c).tendstoUniformlyOn
  have hd := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.mono (le_principal_iff.mp hl : ∀ᶠ g in l, g ∈ pond u) (fun g hg _ hz =>
      ((read_hol c hz.1).mp (hg _ hz.2)).differentiableAt.differentiableWithinAt)) ho
  exact (read_hol' c hx').mpr (hd.analyticOnNhd ho _ hx'')

instance complete (u : Set S) : CompleteSpace ↥(pond u) :=
  IsClosed.completeSpace_coe (s := (pond u : Set (Pool S)))

omit [IsSurface S] in
lemma extend {B : ℝ} (hB : 0 ≤ B) (hg : ∀ x ∈ u, HolAt g x)
    (hb : ∀ x ∈ u, ‖g x‖ ≤ B) :
    ∃ f : BoundedFunctions u, EqOn (tap f) g u ∧ ‖f‖ ≤ B := by
  let t := u.indicator g
  have ht (x) : ‖t x‖ ≤ B := by
    by_cases hx : x ∈ u
    · simpa [t,hx] using hb x hx
    · simpa [t,hx]
  let p : Pool S := ⟨t,memℓp_infty ⟨B,by rintro _ ⟨_,rfl⟩; exact ht _⟩⟩
  refine ⟨⟨p,?_⟩, fun _ hx => indicator_of_mem hx _, lp.norm_le_of_forall_le (f := p) hB ht⟩
  intro x hx
  exact hol_congr (hg x (interior_subset hx)) ((isOpen_interior.eventually_mem hx).mono fun _ hy =>
    (indicator_of_mem (interior_subset hy) _).symm)

section
omit [IsSurface S]

lemma read (f : BoundedFunctions u) (hu : IsOpen u) (hz : z ∈ c.source) (hx : c z ∈ u) :
    AnalyticAt ℂ (tap f ∘ c) z := (read_hol c hz).mp (hol f hu hx)

lemma limitDer (f : BoundedFunctions u) (hu : IsOpen u) (c : Tile S) :
    TendstoLocallyUniformlyOn (fun f => deriv (tap f ∘ c)) (deriv (tap f ∘ c)) (𝓝 f)
      (c.source ∩ c ⁻¹' u) :=
  ((uniform (continuous_subtype_val.tendsto f)).comp c).tendstoUniformlyOn.tendstoLocallyUniformlyOn.deriv
    (Eventually.of_forall fun g _ hz => (read g hu hz.1 hz.2).differentiableAt.differentiableWithinAt)
    (c.continuousOn.isOpen_inter_preimage c.open_source hu)

def spray (hu : IsOpen u) (hz : z ∈ c.source) (hx : c z ∈ u) : BoundedFunctions u →L[ℂ] ℂ where
  toFun f := deriv (tap f ∘ c) z
  map_add' f g := deriv_add (read f hu hz hx).differentiableAt (read g hu hz hx).differentiableAt
  map_smul' _ f := deriv_const_mul _ (read f hu hz hx).differentiableAt
  cont := continuous_iff_continuousAt.mpr fun f => (limitDer f hu c).tendsto_at ⟨hz,hx⟩

end

lemma stable (hu : IsOpen u) (hv : IsCompact v) (hs : v ⊆ u)
    (hg : ∀ x ∈ v, Coord g x) :
    ∃ ε > (0:ℝ), ∀ f : BoundedFunctions u, ‖f‖ < ε → ∀ x ∈ v, Coord (g + tap f) x := by
  suffices h : ∀ᶠ f : BoundedFunctions u in 𝓝 0, ∀ x ∈ v, Coord (g + tap f) x by
    obtain ⟨ε,he,h⟩ := nhds_basis_ball.eventually_iff.mp h
    exact ⟨ε,he,fun _ hf => h (mem_ball_zero_iff.mpr hf)⟩
  apply hv.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨c,hc,rfl⟩ := (hg x hx).tile
  have hz : c.symm x ∈ c.source ∩ c ⁻¹' u := ⟨c.map_target hc, by simpa [c.right_inv hc] using hs hx⟩
  obtain ⟨t,ht,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp (limitDer 0 hu c) 1 zero_lt_one _ hz
  rw [(c.continuousOn.isOpen_inter_preimage c.open_source hu).nhdsWithin_eq hz] at ht
  filter_upwards [continuousAt_fst.eventually he,
    continuousAt_snd ((c.symm.continuousAt hc) ht), continuousAt_snd (hu.mem_nhds (hs hx)),
    continuousAt_snd (c.open_target.mem_nhds hc)]
  rintro ⟨f,y⟩ h1 h2 (hy : y ∈ u) (hy' : y ∈ c.target)
  have hf := hol f hu hy
  have hh := coords c hy'
  refine coord_iff.mpr ⟨hh.1.add hf,fun hn => ?_⟩
  have hd := h1 (c.symm y) h2
  change dist (deriv (fun _ => (0:ℂ)) _) (deriv _ _) < 1 at hd
  rw [← dh_read' c hy' hf,Pi.div_apply] at hd
  rw [dh_add hh.1 hf,add_comm] at hn
  simp [eq_neg_of_add_eq_zero_left hn,hh.dh_ne] at hd

end BoundedFunctions

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
