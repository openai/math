module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Intrinsic

/-! # Approximation in finite-dimensional slices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Closure in some finite-dimensional slice. -/
def Approx (s : Set E) (x : E) : Prop :=
  ∃ (n : ℕ) (f : (Fin n → ℝ) →ₗ[ℝ] E), ∃ p ∈ closure (f ⁻¹' s), f p = x

lemma Approx.map {s : Set E} {x : E} (h : Approx s x) (g : E →ₗ[ℝ] F)
    {t : Set F} (h' : MapsTo g s t) : Approx t (g x) :=
  let ⟨n,f,p,hp,e⟩ := h
  ⟨n,g.comp f,p,by apply closure_mono _ hp; exact fun _ h => h' h,congrArg g e⟩

lemma Approx.mono {s t : Set E} {x : E} (h : Approx s x) (st : s ⊆ t) : Approx t x :=
  h.map .id st

lemma approx_of_mem {s : Set E} {x : E} (h : x ∈ s) : Approx s x := by
  let f : (Fin 1 → ℝ) →ₗ[ℝ] E := (LinearMap.proj 0).smulRight x
  have e : f 1 = x := one_smul ℝ _
  exact ⟨_,f,1,subset_closure (show f 1 ∈ s from e.symm ▸ h),e⟩

open Filter Topology AffineSubspace

lemma Approx.ray {s : Set E} {x : E} (h : Approx s x)
    (plus : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x+y ∈ s)
    (times : ∀ ⦃x⦄, x ∈ s → ∀ ⦃r : ℝ⦄, 0 ≤ r → r • x ∈ s) :
    ∃ y ∈ s, ∀ ε : ℝ, 0 < ε → x + ε • y ∈ s := by
  obtain ⟨n,f,p,hp,rfl⟩ := h
  let V := f ⁻¹' s
  let A := affineSpan ℝ V
  have convex : Convex ℝ s :=
    fun _ ha _ hb _ _ ia ib _ => plus (times ha ia) (times hb ib)
  have hv : V.Nonempty := (mem_closure_iff_frequently.mp hp).exists
  obtain ⟨_,q,hq,-⟩ := hv.intrinsicInterior (convex.linear_preimage f)
  have iq := interior_subset hq
  refine ⟨f q.val,iq,fun ε he => ?_⟩
  obtain ⟨u,hu,sub⟩ := (mem_nhds_subtype _ _ _).mp (mem_interior_iff_mem_nhds.mp hq)

  let g w := ε⁻¹ • (p-w) + q.val
  have tg : Tendsto g (𝓝 p) (𝓝 q.val) := by
    simpa [g] using (show Continuous g by unfold g; fun_prop).tendsto p
  obtain ⟨w,hw,gw⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
    (eventually_mem_set.mpr (tg hu))).exists
  have pa : p ∈ A :=
    closure_minimal (subset_affineSpan ..) A.closed_of_finiteDimensional hp
  have ga : g w ∈ A := vadd_mem_of_mem_direction
    (Submodule.smul_mem _ _ (vsub_mem_direction pa (subset_affineSpan _ _ hw))) q.2
  have ok : f (g w) ∈ s := @sub ⟨_,ga⟩ gw
  have both : f w + ε • f (g w) ∈ s := plus hw (times ok he.le)
  unfold g at both
  rwa [map_add,map_smul,map_sub, smul_add,
    smul_inv_smul₀ he.ne', ← add_assoc, add_sub_cancel] at both

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
