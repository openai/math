module

public import OAI.NumberTheory.Langlands.SatakeEq.AllPowers
public import OAI.NumberTheory.Langlands.SatakeEq.OrbitDensity
import Mathlib.Algebra.Group.Pi.Lemmas

/-! Two places and finite compact type imply finite orbit. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open Extensions

open scoped Pointwise

variable {Z E : Type*} [Group Z] [AddCommGroup E] [Module ℂ E]
  {n : ℕ} (ρ : (Fin n → Z) →* Module.End ℂ E) (x : E)

/-- Fixed-lift Satake equations and root conditions. -/
def PacketStep (f : Z) : Prop :=
  ∃ s : Multiset ℂ, s.card = n ∧ 0 ∉ s ∧
    ∀ k ∈ firstPowers n, ∑ i, ρ (Pi.mulSingle i (f ^ k)) x = s.zpowerSum k • x

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]

theorem finiteOrbit_two (d : Z →* Multiplicative ℝ) (t : Multiplicative ℝ →* Z)
    (hd : ∀ r, d (t r) = r) (ht : ∀ r z, Commute (t r) z)
    (hc : ∀ i, Continuous fun r : ℝ ↦ ρ (Pi.mulSingle i (t (.ofAdd r))) x)
    (hk : ∀ i, FiniteOrbit ρ x (Pi.mulSingle i '' (d.ker : Set Z)))
    {a b : Z} (ha : PacketStep ρ x a) (hb : PacketStep ρ x b)
    (hab : Irrational ((d a).toAdd / (d b).toAdd)) : FiniteOrbit ρ x Set.univ := by
  apply FiniteOrbit.of_single
  intro i
  let ι := MonoidHom.mulSingle (fun _ ↦ Z) i
  let τ := ι.comp t
  have hz (z : Z) : z⁻¹ * t (d z) ∈ d.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hd, inv_mul_cancel]
  have hm (f : Z) (h : PacketStep ρ x f) : FiniteOrbit ρ x
      (Subgroup.zpowers (τ (d f))) := by
    have e : τ (d f) = ι f * ι (f⁻¹ * t (d f)) := by rw [← map_mul, mul_inv_cancel_left]; rfl
    rw [e]
    apply FiniteOrbit.zpowers_mul
    · obtain ⟨s, hs, hs', h⟩ := h
      exact FiniteOrbit.of_recurrence ((recurrence s hs hs' ρ x f h).1 i)
    · apply (hk i).mono
      rintro _ ⟨k, rfl⟩
      exact ⟨_, d.ker.zpow_mem (hz f) k, map_zpow ι _ k⟩
    · exact (((Commute.refl f).inv_right).mul_right (ht _ f).symm).map ι
  have H : FiniteOrbit ρ x (Set.range τ) :=
    FiniteOrbit.time τ (hc i) hab (hm a ha) (hm b hb)
  refine (H.mul (hk i) ?_).mono ?_
  · rintro _ ⟨r, rfl⟩ _ ⟨z, -, rfl⟩
    exact (ht r z).map ι
  · rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨d z, rfl⟩, _, ⟨_, d.ker.inv_mem (hz z), rfl⟩, ?_⟩
    change ι (t (d z)) * ι _ = ι z
    rw [← map_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.SatakeEq
