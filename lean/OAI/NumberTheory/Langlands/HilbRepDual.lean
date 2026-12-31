module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.NumberTheory.Langlands.HilbRepOps

/-!
# Contragredient

We realize the contragredient on `StrongDual`. Its orbits are automatically
weakly continuous. For Baire groups (in particular locally compact ones), this
implies norm continuity: by semicontinuity the squared norm is continuous at
some point, hence the orbit is norm continuous there; now translate.

Open scope `HilbRep` for the Hilbert instance on the dual.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace

namespace OAI.NumberTheory.Langlands

section

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

/-- A lower-semicontinuous function has a dense set of points of continuity. -/
lemma dense_continuousAt_of_lowerSemicontinuous {f : X → ℝ} (h : LowerSemicontinuous f) :
    Dense {x | ContinuousAt f x} := by
  let S (q : ℚ) := f ⁻¹' Iic (q : ℝ)
  have hd : Dense (⋂ q, interior (S q) ∪ (S q)ᶜ) := by
    apply dense_iInter_of_isOpen
    · exact fun q => isOpen_interior.union
        (lowerSemicontinuous_iff_isClosed_preimage.mp h _).isOpen_compl
    · intro q x
      rw [closure_union, closure_compl]
      exact (em (x ∈ interior (S q))).imp (fun hmem => subset_closure hmem) id
  refine hd.mono fun x hx => ?_
  refine tendsto_order.mpr ⟨h.lowerSemicontinuousAt x, fun r hr => ?_⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
  rcases mem_iInter.mp hx q with hmem | hn
  · exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hmem)).mono
      fun _ hy => lt_of_le_of_lt hy hq'
  · exact (hn hq.le).elim

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma dense_continuousAt_of_inner {f : X → E}
    (h : ∀ y, Continuous fun x => ⟪y, f x⟫_𝕜) :
    Dense {x | ContinuousAt f x} := by
  let q (x : X) := ‖f x‖ ^ 2
  let l (y : E) (x : X) := 2 * RCLike.re ⟪y, f x⟫_𝕜 - ‖y‖ ^ 2
  have hl (y) : Continuous (l y) :=
    (continuous_const.mul (RCLike.continuous_re.comp (h y))).sub continuous_const
  have e (x y) : dist (f x) y ^ 2 = q x - l y x := by
    rw [dist_comm, dist_eq_norm, norm_sub_sq (𝕜 := 𝕜)]
    unfold q l
    ring
  have hq : LowerSemicontinuous q := by
    intro x r hr
    have hqx : q x = l (f x) x :=
      sub_eq_zero.mp (by rw [← e, dist_self]; simp)
    rw [hqx] at hr
    filter_upwards [(hl (f x)).continuousAt.eventually (lt_mem_nhds hr)] with z hz
    exact lt_of_lt_of_le hz (sub_nonneg.mp (by rw [← e]; exact sq_nonneg _))
  refine (dense_continuousAt_of_lowerSemicontinuous hq).mono fun x (hx : ContinuousAt q x) => ?_
  have hc : ContinuousAt (fun z => dist (f z) (f x) ^ 2) x := by
    simp_rw [e]
    exact hx.sub (hl _).continuousAt
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_sq dist_nonneg, dist_self, Real.sqrt_sq (le_refl 0)] using hc.sqrt.tendsto

end

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma continuous_orbit_of_inner [IsTopologicalGroup G] [BaireSpace G]
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (ρ : G →* E →L[𝕜] E) (x : E)
    (h : ∀ y, Continuous fun g => ⟪y, ρ g x⟫_𝕜) :
    Continuous fun g => ρ g x := by
  obtain ⟨a, ha⟩ := (dense_continuousAt_of_inner h).nonempty
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hi : ContinuousAt (fun g' => ρ (a * g⁻¹ * g') x) g :=
    ContinuousAt.comp (g := fun g' => ρ g' x)
      (by rw [inv_mul_cancel_right]; exact ha)
      (continuous_const.mul continuous_id').continuousAt
  have h' := (ρ (a * g⁻¹)⁻¹).continuous.continuousAt.comp hi
  simpa only [Function.comp_def, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left] using h'

namespace HilbRep

variable (π : HilbRep G)

/-- Contragredient action. -/
def dualAction : G →* StrongDual ℂ π →L[ℂ] StrongDual ℂ π where
  toFun g := (ContinuousLinearMap.compL ℂ π π ℂ).flip (π.ρ g⁻¹)
  map_one' := by
    ext l x
    change l (π.ρ (1 : G)⁻¹ x) = l x
    rw [inv_one, map_one, one_apply_eq_self]
  map_mul' g h := by
    ext l x
    change l (π.ρ (g * h)⁻¹ x) = l (π.ρ h⁻¹ (π.ρ g⁻¹ x))
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

lemma inner_toDual_left (x : π) (l : StrongDual ℂ π) :
    ⟪toDual ℂ π x, l⟫_ℂ = l x := by
  obtain ⟨y, rfl⟩ := (toDual ℂ π).surjective l
  rw [inner_toDual_toDual]
  rfl

variable [IsTopologicalGroup G] [BaireSpace G]

lemma continuous_dualAction (l : StrongDual ℂ π) :
    Continuous fun g => π.dualAction g l := by
  refine continuous_orbit_of_inner π.dualAction l fun l' => ?_
  obtain ⟨x, rfl⟩ := (toDual ℂ π).surjective l'
  simp_rw [inner_toDual_left]
  exact l.continuous.comp ((π.continuous_ρ x).comp continuous_inv)

/-- Contragredient representation. -/
abbrev dual : HilbRep G where
  V := StrongDual ℂ π
  ρ := π.dualAction
  continuous_ρ := π.continuous_dualAction

lemma dual_ρ_apply (g : G) (l : StrongDual ℂ π) (x : π) :
    π.dual.ρ g l x = l (π.ρ g⁻¹ x) := rfl

end HilbRep

end OAI.NumberTheory.Langlands
