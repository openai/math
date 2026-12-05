module

public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Yamabe.Manifolds.Smooth.LinearMaps
public import Mathlib.Topology.Algebra.OpenSubgroup

open OAI

/-!
# Lie structures on subgroups

* `Subgroup.lGroup`: using a split subspace with a local exponential compatibility.
* `OpenSubgroup`: inherits Lie structure, with unchanged Lie space.

We always use the induced `Space` on the subtype, so the restricted `LieGroup` has
the expected smoothness properties. In particular, the splitting hypothesis is
here to ensure that the local logarithm is smooth for that structure.

Caveat as usual for `Space` on subtypes: watch out for diamonds in case a normed
space structure (or similar) is also inferred on the subtype. This typically
does not happen for multiplicative groups.
-/

@[expose] public section
noncomputable section

open Yamabe.Manifolds Set Filter Topology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [Space G]

namespace OAI.Yamabe.Fredholm.Subgroup

open _root_.Subgroup

variable (H : Subgroup G)

/-- The inclusion homomorphism. -/
def inclG : H →G G where
  __ := H.subtype
  smooth' := smooth_subtype_val

@[simp] theorem inclG_apply (g : H) : (inclG H) g = g := rfl

instance [SmoothGroup G] : SmoothGroup H where
  smooth_mul := smooth_subtype_iff.mpr
    (((inclG H).smooth.comp smooth_fst).gmul ((inclG H).smooth.comp smooth_snd))
  smooth_inv := smooth_subtype_iff.mpr (inclG H).smooth.ginv

variable [LieGroup G]
  {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
  (ι : L →L[ℝ] Lie G)

theorem lie_exp_mem
    (compat : ∀ᶠ x in 𝓝 0, Lie.exp G x ∈ H ↔ x ∈ range ι)
    (x : L) : Lie.exp G (ι x) ∈ H := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ι x) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, zero_smul] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const (ι x)
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hlim.eventually compat)).exists
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have := H.pow_mem (h.mpr ⟨(n : ℝ)⁻¹ • x, map_smul ι _ x⟩) n
  rwa [← Lie.exp_natCast_smul, smul_smul, mul_inv_cancel₀ hn', one_smul] at this

variable [CompleteSpace L]

/-- Restricted Lie group structure with specified projection used for the logarithm. -/
abbrev lGroupOfLeftInverse (pr : Lie G →L[ℝ] L) (left : Function.LeftInverse pr ι)
    (compat : ∀ᶠ x in 𝓝 0, Lie.exp G x ∈ H ↔ x ∈ range ι) :
    LieGroup H :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := L
    exp := fun x => ⟨Lie.exp G (ι x), (lie_exp_mem H) ι compat x⟩
    log := fun g => pr (Lie.log G g)
    smooth_exp := smooth_subtype_iff.mpr ((Lie.smooth_exp G).comp (smooth_id.clm ι))
    smoothAt_log := (smooth_id.clm pr).comp_smoothAt ((Lie.smoothAt_log G).comp_of_eq ((inclG H).smooth 1) rfl)
    log_exp_eventually := by
      filter_upwards [(ι.continuous.tendsto' 0 0 (map_zero _)).eventually (Lie.log_exp_ee G)] with x hx
      exact (congrArg pr hx).trans (left x)
    exp_log_eventually := by
      have h : Tendsto ((↑) : H → G) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto 1
      have hlog : Tendsto (Lie.log G) (𝓝 1) (𝓝 0) := by
        simpa only [Lie.log_one] using (Lie.smoothAt_log G).continuousAt.tendsto
      filter_upwards [h.eventually (Lie.exp_log_ee G), h.eventually (hlog.eventually compat)] with g hg hg'
      refine Subtype.ext ?_
      change Lie.exp G (ι (pr (Lie.log G g))) = g
      have mem : Lie.log G g ∈ range ι := hg'.mp (by rw [hg]; exact g.property)
      have hpr : ι (pr (Lie.log G g)) = Lie.log G g := by
        obtain ⟨x, hx⟩ := mem
        rw [← hx, left x]
      exact (congrArg (Lie.exp G) hpr).trans hg
    exp_add_smul := by
      intro s t x
      refine Subtype.ext ?_
      change Lie.exp G (ι _) = Lie.exp G (ι _) * Lie.exp G (ι _)
      rw [map_smul, map_smul, map_smul, Lie.exp_add_smul]
  }

variable (split : ∃ pr : Lie G →L[ℝ] L, Function.LeftInverse pr ι)
  (compat : ∀ᶠ x in 𝓝 0, Lie.exp G x ∈ H ↔ x ∈ range ι)

/-- Restricted Lie group structure. -/
abbrev lGroup : LieGroup H :=
  (lGroupOfLeftInverse H) ι split.choose split.choose_spec compat

theorem dLie_inclG :
    letI := (lGroup H) ι split compat
    (inclG H).dLie = ι :=
  letI := (lGroup H) ι split compat
  (inclG H).dLie_unique ι fun _ => rfl

end OAI.Yamabe.Fredholm.Subgroup

namespace Subgroup

export OAI.Yamabe.Fredholm.Subgroup
  (inclG inclG_apply lie_exp_mem lGroupOfLeftInverse lGroup dLie_inclG)

end Subgroup

namespace OAI.Yamabe.Fredholm.OpenSubgroup

open _root_.OpenSubgroup

variable (U : OpenSubgroup G)

/-- The inclusion homomorphism. -/
def inclG : U →G G := U.toSubgroup.inclG

@[simp] theorem inclG_apply (g : U) : (inclG U) g = g := rfl

instance [SmoothGroup G] : SmoothGroup U :=
  inferInstanceAs (SmoothGroup U.toSubgroup)

variable [LieGroup G]

/-- Open subgroups inherit Lie structures with Lie space definitionally unchanged. -/
@[reducible] instance : LieGroup U :=
  U.toSubgroup.lGroupOfLeftInverse (ContinuousLinearMap.id ℝ (Lie G))
    (ContinuousLinearMap.id ℝ (Lie G)) (fun _ => rfl) (by
      have h : ∀ᶠ x in 𝓝 0, Lie.exp G x ∈ U :=
        ((Lie.smooth_exp G).continuous.tendsto' 0 1 (Lie.exp_zero G)) U.mem_nhds_one
      exact h.mono fun x hx => ⟨fun _ => ⟨x, rfl⟩, fun _ => hx⟩)

@[simp] theorem coe_lie_exp (x : Lie U) : (Lie.exp U x : G) = Lie.exp G x := rfl

theorem lie_log (g : U) : Lie.log U g = Lie.log G g := rfl

@[simp] theorem dLie_inclG :
    (inclG U).dLie = ContinuousLinearMap.id ℝ (Lie G) :=
  (inclG U).dLie_unique _ fun _ => rfl

end OAI.Yamabe.Fredholm.OpenSubgroup

namespace OpenSubgroup

export OAI.Yamabe.Fredholm.OpenSubgroup
  (inclG inclG_apply coe_lie_exp lie_log dLie_inclG)

end OpenSubgroup

namespace OAI.Yamabe.Manifolds.SmoothGroupHom

variable {K : Type*} [Group K] [TopologicalSpace K] [Space K]

/-- Restrict the codomain to a subgroup. -/
def codRestrict (f : K →G G) (H : Subgroup G) (h : ∀ k, f k ∈ H) : K →G H where
  __ := f.toMonoidHom.codRestrict H h
  smooth' := smooth_subtype_iff.mpr f.smooth

@[simp] theorem codRestrict_apply (f : K →G G) (H : Subgroup G) (h : ∀ k, f k ∈ H) (k : K) :
    (f.codRestrict H h k : G) = f k := rfl

/-- Restrict the codomain to an open subgroup. -/
def codRestrictOpen (f : K →G G) (U : OpenSubgroup G) (h : ∀ k, f k ∈ U) : K →G U :=
  f.codRestrict U.toSubgroup h

@[simp] theorem codRestrictOpen_apply
    (f : K →G G) (U : OpenSubgroup G) (h : ∀ k, f k ∈ U) (k : K) :
    (f.codRestrictOpen U h k : G) = f k := rfl

@[simp] theorem dLie_codRestrictOpen [LieGroup G] [LieGroup K]
    (f : K →G G) (U : OpenSubgroup G) (h : ∀ k, f k ∈ U) :
    (f.codRestrictOpen U h).dLie = f.dLie := rfl

end OAI.Yamabe.Manifolds.SmoothGroupHom
