module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Axis
public import OAI.NumberTheory.Langlands.SatakeEq.TwoSteps

import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.SatakeEq.FiniteOrbit.OrbitModel

/-! Finite orbit arguments for packets. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open SatakeEq Module

variable {G : Type*} [Group G] {n : ℕ} {R : FRep ℂ (Fin n → G)} {h : Times n → R}

open scoped Pointwise

theorem finiteOrbit_compact (R : FRep ℂ (Fin n → G)) (h : Times n → R) :
    FiniteOrbit (act R) h (Set.range kIncl) := by
  let L : End ℂ R →ₗ[ℂ] (Times n → R) :=
    LinearMap.pi fun t ↦ LinearMap.applyₗ (h t)
  refine FiniteOrbit.of_mem (P := LinearMap.range L) (Finite.iff_fg.mp inferInstance) ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨R.ρ k, funext fun t ↦ (act_compact ..).symm⟩

theorem finiteOrbit_of_time (ht : FiniteOrbit (act R) h (Set.range tIncl)) :
    FiniteOrbit (act R) h Set.univ := by
  apply ((finiteOrbit_compact R h).mul ht ?_).mono
  · exact fun z _ ↦ ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,kPart_mul_tPart z⟩
  · rintro _ _ _ ⟨t,rfl⟩
    exact (tIncl_commute ..).symm

private local instance tv : TopologicalSpace R := moduleTopology ℂ R
private local instance : IsModuleTopology ℂ R := ⟨rfl⟩
private local instance : IsTopologicalAddGroup R := IsModuleTopology.isTopologicalAddGroup ℂ R
private local instance : T2Space R := by
  let e := (finBasis ℂ R).equivFun
  have hc := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact T2Space.of_injective_continuous e.injective hc

variable [TopologicalSpace G]

private theorem Regular.orbit (hr : Regular R h) (hc : R.IsContinuous) :
    Continuous (fun z ↦ act R z h) := by
  have hh : Continuous h := by
    let b := finBasis ℂ R
    exact (continuous_finsetSum Finset.univ fun i _ ↦ (hr (b.coord i)).smul
      (continuous_const (y := b i))).congr fun _ ↦ b.sum_repr _
  apply continuous_pi
  intro t
  simp only [act_apply]
  exact hc.action.comp (continuous_kPart.prodMk
    (hh.comp (continuous_const.mul continuous_tPart)))


theorem Regular.finiteOrbit (hr : Regular R h) (hc : R.IsContinuous)
    {a b : Multiplicative ℝ × G}
    (ha : PacketStep (act R) h a) (hb : PacketStep (act R) h b)
    (hab : Irrational (a.1.toAdd / b.1.toAdd)) :
    FiniteOrbit (act R) h Set.univ := by
  refine finiteOrbit_two _ _ (MonoidHom.fst _ _) (MonoidHom.inl _ _)
    (fun _ ↦ rfl) ?_ ?_ ?_ ha hb hab
  · intro t z
    exact Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm)
  · exact fun i ↦ (hr.orbit hc).comp ((continuous_mulSingle i).comp
      (continuous_ofAdd.prodMk continuous_const))
  · intro i
    apply (finiteOrbit_compact ..).mono
    rintro _ ⟨z,hz,rfl⟩
    change z.1 = 1 at hz
    exact ⟨_, axis_ext (by simp [hz]) (kPart_kIncl _)⟩

theorem Regular.model [IsTopologicalGroup G] (hr : Regular R h) (hc : R.IsContinuous)
    (hf : FiniteOrbit (act R) h Set.univ) :
    ∃ X : FRep ℂ (Axis G n), X.IsContinuous ∧
      ∃ (i : X →ₗ[ℂ] (Times n → R)) (w : X), ∀ z, act R z h = i (X.ρ z w) := by
  obtain ⟨X,hX,i,w,-,-,e,rfl⟩ := hf.model (hr.orbit hc)
  exact ⟨X,hX,i,w,fun z ↦ e z w⟩

theorem Regular.eigen (hr : Regular R h) (hc : R.IsContinuous)
    (hf : FiniteOrbit (act R) h Set.univ) (hne : h ≠ 0) :
    ∃ w : R, w ≠ 0 ∧ ∃ χ : Times n →ₜ* ℂ,
      ∀ (z : Fin n → Axis G n) (c : ℂ), ∑ i, act R (z i) h = c • h →
        ∑ i, χ (tPart (z i)) • R.ρ (kPart (z i)) w = c • w := by
  let ρ := (act R).comp tIncl
  have ht : FiniteOrbit ρ h Set.univ :=
    (comp_univ_iff ..).mpr (hf.mono (Set.subset_univ _))
  obtain ⟨y,hy,hy',χ,hχ⟩ := ht.eigen hne ((hr.orbit hc).comp continuous_tIncl)
  have yt t : y t = χ t • y 1 := by
    have eq := congr_fun (hχ t) 1
    change act R (tIncl t) y 1 = _ at eq
    rwa [act_time,one_mul] at eq
  refine ⟨y 1, ?_, χ, fun z c hz ↦ ?_⟩
  · intro e
    exact hy' (funext fun t ↦ (yt t).trans (by rw [e,smul_zero]; rfl))
  let f := ∑ i, act R (z i)
  have le : orbitSpan ρ h Set.univ ≤ LinearMap.ker (f - c • 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,-,rfl⟩
    have hm : Commute (ρ t) f :=
      Commute.sum_right _ _ _ fun i _ ↦ (tIncl_commute t (z i)).map (act R)
    have fh : f h = c • h := by rw [← hz, ← LinearMap.sum_apply]
    change f (ρ t h) - c • ρ t h = 0
    rw [← End.mul_apply, ← hm.eq, End.mul_apply, fh, map_smul, sub_self]
  have e : f y = c • y := sub_eq_zero.mp (le hy)
  have e1 := congr_fun e 1
  unfold f at e1
  rw [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply] at e1
  rw [← e1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [act_apply, one_mul, yt (tPart (z i)), map_smul]

theorem Regular.finiteOrbit_of_diff (hr : Regular R h) (hc : R.IsContinuous)
    (d : ℕ) (hd : ∀ t, ((act R (tIncl t) - 1)^d) h = 0) :
    FiniteOrbit (act R) h Set.univ := by
  let ρ := (act R).comp tIncl
  have H (t : Times n) : FiniteOrbit ρ h (Subgroup.zpowers t) := by
    apply FiniteOrbit.of_recurrence (roots := Multiset.replicate d 1)
    simpa [poly, ρ] using hd t
  apply finiteOrbit_of_time
  apply (comp_univ_iff ..).mp
  apply FiniteOrbit.of_single
  intro i
  have hirr : Irrational (√2 / 1) := by simpa using irrational_sqrt_two
  refine FiniteOrbit.time (MonoidHom.mulSingle (fun _ ↦ Multiplicative ℝ) i) ?_
    hirr (H _) (H _)
  exact (hr.orbit hc).comp (continuous_tIncl.comp ((continuous_mulSingle i).comp
    continuous_ofAdd))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
