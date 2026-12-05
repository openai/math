module

public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.SectionTests
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle

namespace OAI

/-!
# Algebra of the curvature tensor

These lemmas are about raw operations; no LC properties needed.
-/

public section
noncomputable section

namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : X} {s : Set X}

lemma Bundle.SmoothFiberMetricWithin.eventually_smoothMetricWithin [RegularModel X ⊤]
    {g : Riemannian X} {n : ℕ∞} (hg : g.SmoothMetricWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, g.SmoothMetricWithin n s y := by
  have hT : (tangentBundle X).RegularWithin n s x := (regular_tangentBundle X).regularWithin
  filter_upwards [hg.smoothSectionWithin.eventually (hT.hom (hT.hom regularWithin_one)), eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr hg.eventually_isGram] with y hy hys hg'
  refine ⟨hy, ?_⟩
  rw [insert_eq_of_mem hys]
  exact hg'

variable [FiniteDimensional ℝ E]

lemma IsGram.trace_scaled
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Gram E} (hg : IsGram g) {c : ℝ} (hc : 0 < c) (b : E →L[ℝ] E →L[ℝ] V) :
    Gram.trace (c • g) b = c⁻¹ • g.trace b := by
  obtain ⟨e,he⟩ := hg.exists_frame
  have hi (u : E) : (c • g).inverse (g u) = c⁻¹ • u := by
    calc
      _ = (c • g).inverse ((c • g) (c⁻¹ • u)) := by
        rw [map_smul, smul_apply, inv_smul_smul₀ hc.ne']
      _ = _ := (hg.smul hc).inverse_apply _
  rw [Gram.trace_of_sum _ (l := fun i => g (e i)) he.sum_repr]
  simp_rw [hi, map_smul, ← Finset.smul_sum, he.trace]

namespace Riemannian

lemma curvatureWithin_eq (g : Riemannian X) (s : Set X) (x : X) (u : E) :
    g.curvatureWithin s x u = Alternating.to1 (Alternating.contract u ((tangentBundle X).curvatureWithin (g.leviCivitaWithin s) s x)) := by
  rw [curvatureWithin]
  rfl

lemma curvatureWithin_apply (g : Riemannian X) (s : Set X) (x : X) (u v : E) :
    g.curvatureWithin s x u v = (tangentBundle X).curvatureWithin (g.leviCivitaWithin s) s x ![u,v] := by
  rw [curvatureWithin_eq, Alternating.to1_apply, Alternating.contract_apply]
  congr 1
  ext i; fin_cases i <;> rfl

lemma curvatureWithin_swap (g : Riemannian X) (s : Set X) (x : X) (u v : E) :
    g.curvatureWithin s x u v = -g.curvatureWithin s x v u := by
  rw [curvatureWithin_eq, curvatureWithin_eq, ← Alternating.to0_contract, ← Alternating.to0_contract,
    Alternating.contract_swap, Alternating.to0_neg]

lemma curvature_apply (g : Riemannian X) (x : X) (u v : E) :
    g.curvature x u v = (tangentBundle X).curvature g.leviCivita x ![u,v] :=
  curvatureWithin_apply g _ x u v

lemma curvature_swap (g : Riemannian X) (x : X) (u v : E) :
    g.curvature x u v = -g.curvature x v u :=
  curvatureWithin_swap g _ x u v

lemma ricciWithin_apply (g : Riemannian X) (s : Set X) (x : X) (u v : E) :
    g.ricciWithin s x u v = g x ((g x).trace (g.curvatureWithin s x u)) v := by
  rw [ricciWithin]; rfl

variable {ι : Type*} [Fintype ι] {e : ι → E} {g : Riemannian X}

lemma ricciWithin_eq_sum (he : IsGramFrame (g x) e) (u v : E) :
    g.ricciWithin s x u v = ∑ i, g x (g.curvatureWithin s x u (e i) (e i)) v := by
  rw [ricciWithin_apply, he.trace, map_sum, sum_apply]

lemma scalarWithin_eq_sum (he : IsGramFrame (g x) e) :
    g.scalarWithin s x = ∑ i, ∑ j, g x (g.curvatureWithin s x (e i) (e j) (e j)) (e i) := by
  simp only [scalarWithin, he.trace, ricciWithin_eq_sum he]

lemma scalar_eq_sum (he : IsGramFrame (g x) e) :
    g.scalar x = ∑ i, ∑ j, g x (g.curvature x (e i) (e j) (e j)) (e i) :=
  scalarWithin_eq_sum he

section Reg

open Bundle

variable {Z : Type*} [TopologicalSpace Z] [Space Z]
  {p : Z → X} {g : Z → Riemannian X} {P : VectorBundle Z E} {n : ℕ∞} {t : Set Z} {z : Z}

lemma smoothSectionWithin_curvatureWithin_of_curvatureWithin
    (h : (P.alternatingTensors (P.hom P) 2).SmoothSectionWithin n
      (fun y => (tangentBundle X).curvatureWithin ((g y).leviCivitaWithin s) s (p y)) t z) :
    (P.hom (P.hom (P.hom P))).SmoothSectionWithin n
      (fun y => (g y).curvatureWithin s (p y)) t z := by
  refine smoothSectionWithin_hom_iff_apply.mpr fun u hu => ?_
  simp_rw [curvatureWithin_eq]
  exact (hu.alternatingTensors_contract h).alternatingTensors_to1

lemma smoothSectionWithin_ricciWithin_of_curvatureWithin
    (hg : P.SmoothFiberMetricWithin n (fun y => g y (p y)) t z)
    (h : (P.hom (P.hom (P.hom P))).SmoothSectionWithin n
      (fun y => (g y).curvatureWithin s (p y)) t z) :
    P.gram.SmoothSectionWithin n (fun y => (g y).ricciWithin s (p y)) t z := by
  unfold ricciWithin
  exact hg.smoothSectionWithin.clm_comp ((hg.trace P).clm_comp h)

lemma smoothWithin_scalarWithin_of_ricciWithin
    (hg : P.SmoothFiberMetricWithin n (fun y => g y (p y)) t z)
    (h : P.gram.SmoothSectionWithin n (fun y => (g y).ricciWithin s (p y)) t z) :
    SmoothWithin n (fun y => (g y).scalarWithin s (p y)) t z := by
  unfold scalarWithin
  exact smoothSectionWithin_one.mp ((hg.trace 1).clm_apply h)

end Reg

end Riemannian

end Yamabe.Manifolds

end

end

end OAI
