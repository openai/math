module

public import OAI.NumberTheory.Langlands.HilbRep.Corner
public import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.HilbRep.PI.Capelli
import OAI.NumberTheory.Langlands.HilbRep.PI.SpectralRadical
import OAI.NumberTheory.Langlands.SmRep.Avg

/-! # Uniform admissibility yields the corner identity -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Topology.Langlands

open Module _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] {π : HilbRep G}

private theorem closed_graph : Closed (Graph (π := π)) where
  one := ⟨by simp, by simp⟩
  add h k := ⟨by simp [h.natural,k.natural],
    fun f hf => by simp [h.realize f hf, k.realize f hf]⟩
  smul c h := ⟨by simp [h.natural],fun f hf => by simp [h.realize f hf]⟩
  mul h k := ⟨by simp [h.natural,k.natural],
    fun f hf => by simp [h.realize f hf, k.realize f hf]⟩

private def PairedGraph (A : π →L[ℂ] π) (B : Family G) : Prop :=
  Graph A B ∧ ∃ C, Graph (star A) C

private theorem closed_pairedGraph : Closed (PairedGraph (π := π)) where
  one := ⟨closed_graph.one, 1, by rw [star_one]; exact closed_graph.one⟩
  add := by
    rintro a _ b _ ⟨h,_,h'⟩ ⟨k,_,k'⟩
    exact ⟨closed_graph.add h k, _, (star_add a b).symm ▸ closed_graph.add h' k'⟩
  smul := by
    rintro a _ z ⟨h,_,h'⟩
    exact ⟨closed_graph.smul z h, _, (star_smul z a).symm ▸ closed_graph.smul (star z) h'⟩
  mul := by
    rintro a _ b _ ⟨h,_,h'⟩ ⟨k,_,k'⟩
    exact ⟨closed_graph.mul h k, _, (star_mul a b).symm ▸ closed_graph.mul k' h'⟩

private theorem paired_ρ (hu : π.Unitary) (g : G) :
    PairedGraph (π.ρ g) (fun X => X.ρ g) := by
  have h (g : G) : Graph (π.ρ g) (fun X => X.ρ g) :=
    ⟨fun f => f.comm g, fun _ hf => hf g⟩
  have he : π.ρ g⁻¹ = star (π.ρ g) :=
    (ContinuousLinearMap.eq_adjoint_iff ..).mpr fun x y => (hu.inner_right ..).symm
  exact ⟨h g, _, he ▸ h g⁻¹⟩

variable [IsTopologicalGroup G]

private theorem paired_avg (hu : π.Unitary) {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    PairedGraph (π := π) (π.res K).avg (fun X => X.avg K) := by
  have := isCompact_iff_compactSpace.mp hK
  have he : (π.res K).avg = star (π.res K).avg :=
    (ContinuousLinearMap.eq_adjoint_iff ..).mpr (hu.res K).inner_avg
  have h : Graph (π := π) (π.res K).avg (fun X => X.avg K) :=
    ⟨fun f => f.map_avg hK, fun f hf x =>
      (congrArg π.smVal ((π.smLift f hf).map_avg hK x)).trans (π.smVal_avg hK _)⟩
  exact ⟨h, _, he ▸ h⟩

private theorem PairedGraph.zero {A : π →L[ℂ] π} {B : Family G}
    (h : PairedGraph A B) (hz : ∀ X : SmRep G, X.Irred → B X = 0)
    (hs : ∀ᶠ g in 𝓝 1, π.ρ g * A = A) : A = 0 := by
  obtain ⟨h,C,k⟩ := h
  apply (CStarRing.mul_star_self_eq_zero_iff _).mp
  refine (closed_graph.mul h k).zero ?_ ?_ ?_
  · intro X hi; rw [Pi.mul_apply,hz X hi,zero_mul]
  · simp [IsSelfAdjoint]
  · filter_upwards [hs] with g hg
    rw [← mul_assoc,hg]

omit [IsTopologicalGroup G] in
private theorem capelli_apply {d : ℕ} (x y : Fin d → Family G) (X : SmRep G) :
    capelli x y X = capelli (fun i => x i X) (fun i => y i X) := by
  have h : Closed (fun a b => (a : Family G) X = b) :=
    ⟨rfl, by rintro _ _ _ _ rfl rfl; rfl, by rintro _ _ _ rfl; rfl,
      by rintro _ _ _ _ rfl rfl; rfl⟩
  exact h.capelli (fun _ => rfl) (fun _ => rfl)

private theorem mul_capelli {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ}
    (x y : Fin (d+1) → A) (z : A) (hz : ∀ i, z * x i = x i) :
    z * capelli x y = capelli x y := by
  rw [capelli,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_smul_comm, weave_succ, ← mul_assoc, Function.comp_apply, hz]

theorem corner_avg (hu : π.Unitary) {K : Subgroup G} (hK : IsCO K)
    (bound : ∃ N : ℕ, ∀ X : SmRep G, X.Irred →
      FiniteDimensional ℂ (X.fixed K) ∧ finrank ℂ (X.fixed K) ≤ N) :
    Corner π (π.res K).avg := by
  have := isCompact_iff_compactSpace.mp hK.isCompact
  refine ⟨(π.res K).avg_avg, ?_, ?_⟩
  · intro z hz
    have h : (π.res K).Intertwines (π.res K) z :=
      fun _ x => DFunLike.congr_fun (hz _).eq x
    exact ContinuousLinearMap.ext h.avg
  obtain ⟨N,hN⟩ := bound
  refine ⟨N^2+1, ?_⟩
  intro g l
  let e : π →L[ℂ] π := (π.res K).avg
  let E : Family G := fun X => X.avg K
  let x i := e * π.ρ (g i) * e
  let u i := E * (fun X => X.ρ (g i)) * E
  have he : PairedGraph e E := paired_avg hu hK.isCompact
  have hx i : PairedGraph (x i) (u i) :=
    closed_pairedGraph.mul (closed_pairedGraph.mul he (paired_ρ hu (g i))) he
  refine (closed_pairedGraph.capelli hx (fun i => paired_ρ hu (l i))).zero ?_ ?_
  · intro X hi
    obtain ⟨_,hk⟩ := hN X hi
    rw [capelli_apply]
    exact finite (X.avg K) (X.avg_mem hK.isCompact)
      (Nat.lt_succ_of_le (Nat.pow_le_pow_left hk _))
      (fun i => X.ρ (g i)) _
  · filter_upwards [hK.isOpen.mem_nhds K.one_mem] with k hk
    apply mul_capelli
    intro i
    have he : π.ρ k * e = e :=
      ContinuousLinearMap.ext ((π.res K).ρ_avg ⟨k,hk⟩)
    unfold x
    rw [← mul_assoc, ← mul_assoc, he]

end OAI.NumberTheory.Langlands.HilbRep.PI
