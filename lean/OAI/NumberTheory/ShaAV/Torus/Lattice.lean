module
public import OAI.NumberTheory.ShaAV.Torus.Exp
public import OAI.NumberTheory.ShaAV.Torus.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Compact quotients of a real vector space by discrete periods
-/

public section
noncomputable section

namespace SAV.Torus

open Filter Topology Module

section Periods

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem descend {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    (f : E →+ G) (hf : IsQuotientMap f) (g : E →+ H) (hg : Continuous g)
    (hk : f.ker ≤ g.ker) :
    ∃ t : G →+ H, Continuous t ∧ ∀ v, t (f v) = g v := by
  let t := f.liftOfSurjective hf.surjective ⟨g,hk⟩
  have ht (v : E) : t (f v) = g v := by
    exact f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf.surjective) ⟨g,hk⟩ v
  exact ⟨t, hf.continuous_iff.mpr (hg.congr fun x => (ht x).symm), ht⟩

variable [FiniteDimensional ℝ E] [CompactSpace G]

private theorem kernel_spans (f : E →+ G) (hf : IsQuotientMap f) :
    Submodule.span ℝ (f.ker : Set E) = ⊤ := by
  by_contra h
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨t,hc,ht⟩ := descend f hf g.toAddMonoidHom g.continuous_of_finiteDimensional
    fun _ hx => hk (Submodule.subset_span hx)
  obtain ⟨r,hr⟩ := (isCompact_range hc).bddAbove
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_ne_zero hg (r+1)
  have hx' : t (f x) ≤ r := hr (Set.mem_range_self _)
  have : t (f x) = g x := ht x
  linarith

private theorem kernel_basis (f : E →+ G) (hf : IsQuotientMap f) (hd : DiscreteTopology f.ker)
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ b : E ≃L[ℝ] (Fin n → ℝ), ∀ x,
      f x = 0 ↔ ∀ i, (↑(b x i) : AddCircle (1 : ℝ)) = 0 := by
  let L : Submodule ℤ E := AddSubgroup.toIntSubmodule f.ker
  haveI : DiscreteTopology L := hd
  haveI : IsZLattice ℝ L := ⟨kernel_spans f hf⟩
  let z := finBasisOfFinrankEq ℤ L ((ZLattice.rank ℝ L).trans hn)
  let b := (z.ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv
  have hb (x : L) (i : Fin n) : b x i = (z.equivFun x i : ℝ) :=
    z.ofZLatticeBasis_repr_apply ℝ L x i
  refine ⟨b, ?_⟩
  intro x
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  change x ∈ L ↔ _
  constructor
  · intro hx i
    exact ⟨_, (hb ⟨x,hx⟩ i).symm⟩
  · intro hx
    choose m hm using hx
    obtain ⟨y,rfl⟩ := z.equivFun.surjective m
    have he : (y : E) = x :=
      b.injective (funext fun i => (hb y i).trans (hm i))
    exact he ▸ y.property

private theorem coords_prelim (f : E →+ G) (hf : IsQuotientMap f) (hd : DiscreteTopology f.ker)
    {g : ℕ} (hg : finrank ℝ E = 2*g) :
    ∃ (b : E ≃L[ℝ] (Fin (2*g) → ℝ)) (t : G ≃+ Torus g), Continuous t ∧
      ∀ x i, t (f x) i = (↑(b x i) : AddCircle (1 : ℝ)) := by
  obtain ⟨b,hb⟩ := kernel_basis f hf hd hg
  let q : E →+ Torus g := {
    toFun := fun x i => ↑(b x i)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  have hc : Continuous q :=
    continuous_pi fun i => (AddCircle.continuous_mk' _).comp ((continuous_apply i).comp b.continuous)
  obtain ⟨t,ht,he⟩ := descend f hf q hc (fun _ hx => funext ((hb _).mp hx))
  refine ⟨b, AddEquiv.ofBijective t ⟨?_,?_⟩, ht, fun x i => congr_fun (he x) i⟩
  · rw [injective_iff_map_eq_zero t]
    intro x
    obtain ⟨x,rfl⟩ := hf.surjective x
    rw [he]
    intro hx
    exact (hb x).mpr (congr_fun hx)
  · intro x
    choose y _ hy using fun i => AddCircle.eq_coe_Ico (x i)
    obtain ⟨z,rfl⟩ := b.surjective y
    exact ⟨_, (he z).trans (funext hy)⟩

end Periods

open Asymptotics

variable {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A surjective exponential identifies the group with a standard torus using
a lattice basis of periods. Distances to zero are locally comparable to chart norms. -/
theorem LocalChart.exists_torus (c : LocalChart G E) (hs : Function.Surjective c.exp)
    {g : ℕ} (hg : finrank ℝ E = 2*g) :
    ∃ t : G ≃+ Torus g, Continuous t ∧ Continuous t.symm ∧
      t =Θ[𝓝 0] c.coord := by
  obtain ⟨b,t,ht,he⟩ := coords_prelim c.exp
    (c.exp_open.isQuotientMap c.exp_continuous hs) c.exp_discrete hg
  refine ⟨t, ht, (Continuous.homeoOfEquivCompactToT2 (f := t.toEquiv) ht).symm.continuous, ?_⟩
  have hnorm : ∀ᶠ x in 𝓝 0, ‖t (c.exp x)‖ = ‖b x‖ := by
    have hb : ∀ᶠ x in 𝓝 0, ‖b x‖ < 1 / 2 :=
      b.continuous.norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hb] with x hx
    have hx' (i) : ‖t (c.exp x) i‖ = ‖b x i‖ := by
      rw [he, Real.norm_eq_abs]
      apply (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
      rw [← Real.norm_eq_abs, abs_one]
      exact (norm_le_pi_norm (b x) i).trans hx.le
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hx' i).le.trans (norm_le_pi_norm _ i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hx' i).ge.trans (norm_le_pi_norm _ i)
  rw [← c.map_exp_nhds, IsTheta, isBigO_map, isBigO_map]
  change (t ∘ c.exp) =Θ[𝓝 0] (c.coord ∘ c.exp)
  refine (show (t ∘ c.exp) =Θ[𝓝 0] id from ?_).trans
    ⟨isBigO_iff.mpr ⟨_, c.exp_coord_bound'⟩, isBigO_iff.mpr ⟨_, c.exp_coord_bound⟩⟩
  constructor
  · refine isBigO_iff.mpr ⟨‖b.toContinuousLinearMap‖, ?_⟩
    filter_upwards [hnorm] with x hx using hx.le.trans (b.toContinuousLinearMap.le_opNorm x)
  · refine isBigO_iff.mpr ⟨‖b.symm.toContinuousLinearMap‖, ?_⟩
    filter_upwards [hnorm] with x hx
    rw [Function.comp_apply, hx]
    simpa using b.symm.toContinuousLinearMap.le_opNorm (b x)

end SAV.Torus
