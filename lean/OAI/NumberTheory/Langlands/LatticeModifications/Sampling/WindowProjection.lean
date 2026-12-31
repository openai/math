module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DiskTrap

import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WindowBox
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.Affinoid.Slice
import OAI.AlgebraicGeometry.Langlands.Berk.FinitePush
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateFactorial

/-! The trap on a subdomain projected to a disk. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Affinoid Berk Set

variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [Fintype ι]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

local notation "P" => TateAlg ι K
local notation "X" => TateAlg.X (A := K)

private lemma compact_pull (p : P →ₐ[K] A) (hf : p.Finite)
    {C : Set (P →ₐ[K] K)} (hc : IsCompact C) :
    IsCompact {x : A →ₐ[K] K | x.comp p ∈ C} := by
  rw [isEmbedding_pt.isCompact_iff]
  have e : pt '' {x : A →ₐ[K] K | x.comp p ∈ C} = map p ⁻¹' (pt '' C) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨_,hx,rfl⟩
    · rintro y ⟨x,hx,h⟩
      obtain ⟨z,rfl⟩ := pt_of_map_finite p hf h.symm
      have hz : x = z.comp p := pt_injective h
      subst x
      exact ⟨_,hx,rfl⟩
  rw [e]
  exact ((hc.image continuous_pt).isClosed.preimage (Berk.continuous_map p)).isCompact

variable (p : TateAlg ι K →ₐ[K] A) (hf : p.Finite) (ha : PureDim A (Nat.card ι))
  (M : ℝ) {r : K} (hr : 0 < ‖r‖) (hr' : ‖r‖ < 1)

private def In (p : P →ₐ[K] A) (r : K) (x : A →ₐ[K] K) : Prop :=
  ∀ j, ‖x (p (X j))‖ ≤ ‖r‖

include hf ha hr hr'
local notation "L" => TateAlg Unit K

private lemma step (i : ι) {a b : ℝ} (h : a < b) :
    ∃ C : Set K, IsCompact C ∧ (∀ y ∈ C, ‖y‖ ≤ ‖r‖) ∧
      ∀ u : (A →ₐ[K] K) → ℝ, Window M u → ∀ x, In p r x → u x < a →
        ∃ y, u y < b ∧ y (p (X i)) ∈ C ∧ ∀ j ≠ i, y (p (X j)) = x (p (X j)) := by
  classical
  obtain ⟨C,hc,hs,ht⟩ := disk_trap M h hr hr'
  refine ⟨_,hc,hs,?_⟩
  intro u hu x hx hu'
  let t (j) := if i = j then X () else algebraMap K L (x (p (X j)))
  have hb j : PowerBounded (t j) := by
    unfold t; split
    · exact TateAlg.powerBounded_X _
    · exact .of_norm_le_one (by rw [norm_algebraMap']; exact (hx j).trans hr'.le)
  let g := TateAlg.eval K t hb
  let z := TateAlg.eval K (fun _ : Unit => x (p (X i)))
    (fun _ => .of_norm_le_one ((hx i).trans hr'.le))
  have he : x.comp p = z.comp g := by
    refine tate_ext (by simp) fun j => ?_
    by_cases h : i = j
    · simp [g,z,t,h]
    · simp [g,t,h]
  obtain ⟨B,hB,f,l,w,hf,hi,fg,rfl',wz⟩ :=
    (pureDim_tate K ι).slice ha (IsCurve.disk K) p hf g x z he
  have : Nontrivial B := w.domain_nontrivial
  by_contra hn
  apply hu'.not_ge
  rw [← rfl']
  refine ht l hf hi (fun s => u (s.comp f)) (hu.pull hB f)
    (fun s => hu.bound _) (fun s hs => ?_) w ?_
  · by_contra! h
    have e j : (s.comp f) (p (X j)) = (s.comp l) (t j) := by
      rw [AlgHom.comp_apply, ← AlgHom.comp_apply f p, fg, AlgHom.comp_apply]
      simp [g]
    refine hn ⟨s.comp f,h,by simpa [e,t] using hs,fun j h' => ?_⟩
    rw [e]
    simp only [t, ite_eq_right (Ne.symm h'), AlgHom.commutes]
    rfl
  · rw [← AlgHom.comp_apply,wz]
    simpa [z] using hx i

private lemma steps (s : Finset ι) {a b : ℝ} (h : a < b) :
    ∃ C : ι → Set K, (∀ i, IsCompact (C i)) ∧ (∀ i, ∀ y ∈ C i, ‖y‖ ≤ ‖r‖) ∧
      ∀ u : (A →ₐ[K] K) → ℝ, Window M u → ∀ x, In p r x → u x < a →
        ∃ y, In p r y ∧ u y < b ∧ ∀ i ∈ s, y (p (X i)) ∈ C i := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp,
      fun _ _ _ hx hu => ⟨_,hx,hu.trans h,by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨c,hac,hcb⟩ := exists_between h
    obtain ⟨C,hC,hC',t⟩ := ih hac
    obtain ⟨D,hD,hD',t'⟩ := step p hf ha M hr hr' i hcb
    refine ⟨fun j => C j ∪ D, fun j => (hC j).union hD,
      fun _ _ => Or.rec (hC' _ _) (hD' _), ?_⟩
    intro u hu x hx hv
    obtain ⟨y,hy,hv',h⟩ := t u hu x hx hv
    obtain ⟨z,hv'',hi,hz⟩ := t' u hu y hy hv'
    refine ⟨z, fun j => ?_, hv'', fun j hj => ?_⟩
    · obtain rfl | ne := eq_or_ne j i
      · exact hD' _ hi
      rw [hz j ne]
      exact hy j
    · obtain rfl | ne := eq_or_ne j i
      · exact Or.inr hi
      exact Or.inl (by rw [hz j ne]; exact h _ (by simpa [ne] using hj))

theorem compact_projection {a b : ℝ} (h : a < b) :
    ∃ C : Set (A →ₐ[K] K), IsCompact C ∧ (∀ x ∈ C, ∀ i, ‖x (p (X i))‖ ≤ ‖r‖) ∧
      ∀ u, Window M u → (∀ y ∈ C, b ≤ u y) →
        ∀ x, (∀ i, ‖x (p (X i))‖ ≤ ‖r‖) → a ≤ u x := by
  obtain ⟨C,hC,hC',t⟩ := steps p hf ha M hr hr' .univ h
  refine ⟨_,compact_pull p hf (compact_coords C hC (fun _ _ hj => (hC' _ _ hj).trans hr'.le)),
    fun _ hx _ => hC' _ _ (hx _),?_⟩
  intro u hu hb x hx
  by_contra! h
  obtain ⟨y,_,hv,hy⟩ := t u hu x hx h
  exact hv.not_ge (hb y (fun _ => hy _ (Finset.mem_univ _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
