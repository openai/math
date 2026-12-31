module

public import OAI.NumberTheory.Langlands.SmRep.InductionPairing
public import OAI.NumberTheory.Langlands.SmRep.Dual

/-!
# Dual of compact induction and Frobenius reciprocity for it

The natural pairing gives an isomorphism, as can be seen on compact-open
fixed spaces using sections supported on a single cell.

-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open _root_.Topology

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

variable {f : H →ₜ* G}

namespace Mass

open Topology.Langlands

variable (μ : Mass f) (hf : IsClosedEmbedding f) (π : SmRep H) (σ : SmRep G)
include hf

private lemma exists_cell {K : Subgroup G} (hK : IsCO K) (m : (π.cind f).dual) (x : G) :
    ∃ l : (π.relDual f).fixed (indStab f x K), ∀ v : π.fixed (indStab f x K),
      μ.vol hf x hK * π.eval l v =
        (π.cind f).eval m (π.indSingle f x hK v) := by
  have hJ := indStab_co hf x hK
  obtain ⟨l, hl⟩ := (π.fixedDualEquiv hJ).surjective
    ((μ.vol hf x hK : ℂ)⁻¹ • ((π.cind f).eval m ∘ₗ π.indSingle f x hK))
  refine ⟨⟨l, (relDual_fixed _ _ hJ.isCompact _).mpr l.property⟩, fun v => ?_⟩
  change μ.vol hf x hK * π.fixedDualEquiv hJ l v = _
  rw [hl, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (μ.coe_vol_ne_zero hf x hK)]
  rfl

variable [T2Space G] [TotallyDisconnectedSpace G]

lemma dualHom_surjective : Function.Surjective (μ.dualHom π) := by
  intro m
  obtain ⟨K, hK, hm⟩ := (π.cind f).dual.exists_isCO_fixed m
  choose l hl using μ.exists_cell hf π hK m
  obtain ⟨w, hw, we⟩ := exists_ind_of_cells hK.isOpen (fun c => l c.rep)
  refine ⟨w, (π.cind f).dual_ext fun v => ?_⟩
  rw [← (π.cind f).eval_avg_of_mem hK.isCompact hm v,
      ← (π.cind f).eval_avg_of_mem hK.isCompact ((μ.dualHom π).mem_fixed hw) v]
  refine indSingle_induction
    (P := fun u => (π.cind f).eval (μ.dualHom π w) u = (π.cind f).eval m u)
    hK ((π.cind f).avg_mem hK.isCompact v) (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c u
    rw [μ.dualHom_single hf _ _ hw, we]
    exact hl c.rep u

lemma dualHom_injective : Function.Injective (μ.dualHom π) := by
  rw [injective_iff_map_eq_zero]
  intro w he
  obtain ⟨K, hK, hw⟩ := ((π.relDual f).ind f).exists_isCO_fixed w
  refine ext_ind _ _ fun x => ?_
  rw [map_zero]
  have hJ := indStab_co hf x hK
  refine π.dual_ext fun v => ?_
  rw [map_zero, LinearMap.zero_apply,
    ← π.eval_avg_of_mem hJ.isCompact
      ((relDual_fixed f _ hJ.isCompact _).mp (evalInd_fixed hw x)) v]
  have hv := μ.dualHom_single hf x hK hw ⟨_, π.avg_mem hJ.isCompact v⟩
  rw [he, map_zero, LinearMap.zero_apply] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (μ.coe_vol_ne_zero hf x hK)

/-- Dual of compact induction is full induction of the relative dual. -/
def cindDual : ((π.relDual f).ind f).Iso (π.cind f).dual :=
  (μ.dualHom π).ofBijective ⟨μ.dualHom_injective hf π, μ.dualHom_surjective hf π⟩

lemma cindDual_apply (l : (π.relDual f).ind f) :
    μ.cindDual hf π l = μ.dualHom π l := rfl

/-- Frobenius reciprocity for compact induction, pairing version. -/
def cindEquiv :
    (σ.pull f).Hom (π.relDual f) ≃ₗ[ℂ] (π.cind f).Hom σ.dual :=
  ((π.relDual f).indEquiv f σ).symm.trans
    (((Iso.refl σ).homCongr (μ.cindDual hf π)).trans (Hom.flipEquiv _ _))

lemma eval_cindEquiv (T : (σ.pull f).Hom (π.relDual f)) (v : π.cind f) (y : σ) :
    σ.eval (μ.cindEquiv hf π σ T v) y = μ.val (pairingDensity (T.toInd y) v) := rfl

lemma cindEquiv_single (T : (σ.pull f).Hom (π.relDual f)) {K : Subgroup G}
    (hK : IsCO K) (x : G) (u : π.fixed (indStab f x K)) {y : σ} (hy : y ∈ σ.fixed K) :
    σ.eval (μ.cindEquiv hf π σ T (π.indSingle f x hK u)) y =
      μ.vol hf x hK * π.eval (T (σ.ρ x y)) u :=
  μ.dualHom_single hf x hK (T.toInd.mem_fixed hy) u

open _root_.MeasureTheory MeasureTheory.Measure

variable [SecondCountableTopology G] [SecondCountableTopology H]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
variable {dg ν : Measure G} {dh : Measure H} [IsHaarMeasure dg] [IsHaarMeasure dh]

lemma cindDual_ofMeasure (h : IsQHaar f.toMonoidHom dh dg ν)
    (l : (π.relDual f).ind f) (v : π.cind f) :
    (π.cind f).eval ((Mass.ofMeasure hf h).cindDual hf π l) v =
      ∫ g, modulus G g *
        π.eval ((π.relDual f).evalInd f g l) (π.evalCind f g v) ∂ν := rfl

lemma cindEquiv_ofMeasure (h : IsQHaar f.toMonoidHom dh dg ν)
    (T : (σ.pull f).Hom (π.relDual f)) (v : π.cind f) (y : σ) :
    σ.eval ((Mass.ofMeasure hf h).cindEquiv hf π σ T v) y =
      ∫ g, modulus G g * π.eval (T (σ.ρ g y)) (π.evalCind f g v) ∂ν := rfl

end Mass

variable [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]

lemma dual_cind (π : SmRep H) (hf : IsClosedEmbedding f) :
    (π.cind f).dual.IsIso ((π.dual.twist (relMod f)).ind f) := by
  obtain ⟨μ⟩ := Mass.nonempty hf
  exact (μ.cindDual hf π).symm.isIso

lemma dual_cind_cocompact (π : SmRep H) (hf : IsClosedEmbedding f) (hc : IsCocompact f) :
    (π.cind f).dual.IsIso ((π.dual.twist (relMod f)).cind f) :=
  (π.dual_cind hf).trans (cindIsoInd _ hc).symm.isIso

end OAI.NumberTheory.Langlands.SmRep
