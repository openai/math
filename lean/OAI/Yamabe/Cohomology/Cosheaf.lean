module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI

/-!
# Functional gluing over an open-indexed family of subspaces

We consider systems of subspaces indexed by opens and preserving joins and binary meets.
These express how a global vector space is assembled by spanning from local vector spaces.
They have a useful dual gluing operation: compatible linear functionals on the local subspaces
are induced by one linear functional on the global space.
-/

open TopologicalSpace

namespace Yamabe.Cohomology.AlexanderSpanier

/-- A system of subspaces indexed by open sets, preserving joins and binary meets. -/
public structure SupportCosheaf (X : Type*) [TopologicalSpace X]
    (E : Type*) [AddCommGroup E] [Module ℚ E] where
  subspace : Opens X → Submodule ℚ E
  sSup : ∀ s, subspace (sSup s) = ⨆ u ∈ s, subspace u
  inf : ∀ u w, subspace (u ⊓ w) = subspace u ⊓ subspace w

namespace SupportCosheaf

variable {X : Type*} [TopologicalSpace X]
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    (s : SupportCosheaf X E)

public lemma iSup {ι : Sort*} (U : ι → Opens X) : s.subspace (⨆ i, U i) = ⨆ i, s.subspace (U i) := by
  exact (s.sSup (Set.range U)).trans iSup_range

public lemma mono : Monotone s.subspace :=
  fun _ _ h => le_inf_iff.mp (by rw [← s.inf, inf_of_le_left h]) |>.2

/-- Uniqueness on spans. -/
public lemma ext_on {ι : Sort*} (U : ι → Opens X) (g h : E →ₗ[ℚ] ℚ)
    (H : ∀ i x, x ∈ s.subspace (U i) → g x = h x) :
    ∀ x ∈ s.subspace (⨆ i, U i), g x = h x := by
  have : g - h ∈ (s.subspace (⨆ i, U i)).dualAnnihilator := by
    rw [s.iSup, Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf]
    simpa only [Submodule.mem_dualAnnihilator, LinearMap.sub_apply, sub_eq_zero] using H
  simpa only [Submodule.mem_dualAnnihilator, LinearMap.sub_apply, sub_eq_zero] using this

open Filter

/-- A linear "limit" giving the eventual value on eventually constant nets. -/
private lemma exists_limit (ι : Type*) (l : Filter ι) [l.NeBot] :
    ∃ L : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ x : ι → ℚ, ∀ b, (∀ᶠ i in l, x i = b) → L x = b := by
  let z : Submodule ℚ (ι → ℚ) := {
    carrier := {x | ∀ᶠ i in l, x i = 0}
    zero_mem' := Eventually.of_forall (fun _ => rfl)
    add_mem' := fun {x y} hx hy => (Eventually.and hx hy).mono fun i ⟨hi, hi'⟩ =>
      show x i + y i = 0 from by rw [hi, hi', zero_add]
    smul_mem' := fun r x hx => Eventually.mono hx fun i hi =>
      show r • x i = 0 from by rw [hi, smul_zero]
  }
  have h : (1 : ι → ℚ) ∉ z := fun hz => by
    obtain ⟨_, hi⟩ := Eventually.exists hz
    exact one_ne_zero hi
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨φ, hφ, h1⟩ := h
  refine ⟨(φ 1)⁻¹ • φ, fun x b hx => ?_⟩
  have hz : x - b • (1 : ι → ℚ) ∈ z :=
    hx.mono fun i hi => by simpa [sub_eq_zero] using hi
  have : φ x = b * φ 1 := by
    simpa [sub_eq_zero] using (Submodule.mem_dualAnnihilator _).mp hφ _ hz
  rw [LinearMap.smul_apply, smul_eq_mul, this, mul_comm b, ← mul_assoc,
    inv_mul_cancel₀ h1, one_mul]

/-- Gluing. Compatible functionals on a family of opens are induced by one global functional. -/
public theorem glue {ι : Type*} (U : ι → Opens X) (g : ι → E →ₗ[ℚ] ℚ)
    (h : ∀ i j, ∀ x ∈ s.subspace (U i ⊓ U j), g i x = g j x) :
    ∃ a : E →ₗ[ℚ] ℚ, ∀ i x, x ∈ s.subspace (U i) → a x = g i x := by
  classical
  have finite (I : Finset ι) : ∃ a : E →ₗ[ℚ] ℚ, ∀ i ∈ I, ∀ x ∈ s.subspace (U i), a x = g i x := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i I _ ih =>
      obtain ⟨a, ha⟩ := ih
      let V := ⨆ j : I, U j
      have hc : ∀ x ∈ s.subspace (U i ⊓ V), g i x = a x := by
        rw [show U i ⊓ V = ⨆ j : I, U i ⊓ U j from inf_iSup_eq _ _]
        refine s.ext_on _ _ _ (fun j x hx => (h _ _ x hx).trans ?_)
        exact (ha j j.prop x (s.mono inf_le_right hx)).symm
      have hw : g i - a ∈ (s.subspace (U i ⊓ V)).dualAnnihilator := by
        simpa only [Submodule.mem_dualAnnihilator, LinearMap.sub_apply, sub_eq_zero] using hc
      rw [s.inf, Subspace.dualAnnihilator_inf_eq] at hw
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hw
      refine ⟨c + a, fun j hj x hx => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [← eq_sub_iff_add_eq.mp hbc]
        simp only [LinearMap.add_apply,
          (Submodule.mem_dualAnnihilator _).mp hb x hx, zero_add]
      · have hv : x ∈ s.subspace V := s.mono (le_iSup (fun j : I => U j) ⟨j, hj'⟩) hx
        rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator _).mp hc x hv,
          zero_add, ha j hj' x hx]
  choose a ha using finite
  obtain ⟨L, hL⟩ := exists_limit (Finset ι) atTop
  exact ⟨L.comp (LinearMap.pi a), fun i x hx =>
    hL _ _ <| (eventually_ge_atTop ({i} : Finset ι)).mono
      fun I hI => ha I i (hI (Finset.mem_singleton_self _)) x hx⟩

end SupportCosheaf
end Yamabe.Cohomology.AlexanderSpanier

end OAI
