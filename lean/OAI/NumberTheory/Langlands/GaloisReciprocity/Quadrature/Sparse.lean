module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Edges
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Polygon
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sparse quadrature upper bounds

In fact use the number d of distinct ratios including inverses.
For Carathéodory use d real coordinates: just take real plus
imaginary part, also at the inverse.
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


private theorem compress {K : Type} [Fintype K] (f : ℕ → K → ℝ)
    (h : 0 ∈ convexHull ℝ (Set.range f)) :
    ∃ N ≤ Fintype.card K + 1, ∃ (m : Fin N → ℕ) (a : Blend (Fin N)),
      Injective m ∧ ∑ j, a.w j • f (m j) = 0 := by
  obtain ⟨I,inst,v,w,hv,ind,pos,sum,ok⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let e := (Fintype.equivFin I).symm
  choose n eq using fun i => hv (Set.mem_range_self i)
  refine ⟨_,?_,n ∘ e,⟨w ∘ e,fun j => pos _,(e.sum_comp w).trans sum⟩,?_,?_⟩
  · refine ind.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ _)
    refine (Submodule.finrank_le _).trans ?_
    simp
  · intro j k h
    apply e.injective
    apply ind.injective
    rw [←eq,←eq]
    exact congrArg f h
  · simpa only [Function.comp_apply,eq] using
      (e.sum_comp fun i => w i • v i).trans ok

private def sample (s : Finset Circle) (n : ℕ) (z : s) : ℝ :=
  (Complex.reLm + Complex.imLm) ((z.val : ℂ) ^ n)

private theorem sample_zero (s : Finset Circle) (hs : ∀ z ∈ s, z⁻¹ ∈ s)
    {J : Type} [Fintype J] (m : J → ℕ) (w : J → ℝ) :
    ∑ j, w j • sample s (m j) = 0 ↔
      ∀ z ∈ s, pulse w (fun j => m j) z = 0 := by
  let P := pulse w (fun j => m j)
  let H := Complex.reLm + Complex.imLm
  have at_z (z : s) : (∑ j, w j • sample s (m j)) z = H (P z) := by
    simp only [Finset.sum_apply,Pi.smul_apply,P,pulse,zpow_natCast,
      ← Complex.real_smul,map_sum,map_smul]
    rfl
  constructor
  · intro h z hz
    have t (y) (hy : y ∈ s) : (P y).re + (P y).im = 0 :=
      (at_z ⟨y,hy⟩).symm.trans (congrFun h _)
    have t' := t _ (hs z hz)
    rw [show P z⁻¹ = conj (P z) from pulse_inv ..,Complex.conj_re,Complex.conj_im] at t'
    change P z = 0
    exact Complex.ext (by simp; linarith [t z hz]) (by simp; linarith [t z hz])
  · intro h
    funext z
    rw [at_z,show P z = 0 from h z z.property,map_zero]
    rfl

theorem sparse (s : Finset Circle) (hs : ∀ z ∈ s, z⁻¹ ∈ s)
    (hne : ∀ z ∈ s, z ≠ 1) :
    ∃ N ≤ s.card + 1, ∃ (m : Fin N → ℕ) (a : Blend (Fin N)),
      Injective m ∧ ∀ z ∈ s, pulse a.w (fun j => m j) z = 0 := by
  have hull : 0 ∈ convexHull ℝ (Set.range (sample s)) := by
    obtain ⟨a,ha⟩ := window s id hne _ le_rfl
    rw [← (sample_zero s hs Fin.val a.w).mpr ha]
    exact (convex_convexHull ..).sum_mem (fun j _ => (a.pos j).le) a.sum
      (fun j _ => subset_convexHull _ _ (Set.mem_range_self _))
  obtain ⟨N,hN,m,a,inj,kill⟩ := compress _ hull
  exact ⟨N,by simpa using hN,m,a,inj,(sample_zero s hs m a.w).mp kill⟩

variable {I : Type} {u : I → Circle}

theorem Edges.sparse_quadrature (E : Edges I) (hu : Injective u) :
    ∃ N ≤ E.points.card + 1, ∃ (m : Fin N → ℕ) (a : Blend (Fin N)),
      Injective m ∧ E.Kills u a.w (fun j => m j) := by
  classical
  let s := E.points.image (ratio u)
  have hs : ∀ z ∈ s, z⁻¹ ∈ s := by
    simp only [s,Finset.mem_image]
    rintro _ ⟨⟨i,j⟩,hp,rfl⟩
    exact ⟨(j,i),E.flip hp,(inv_div ..).symm⟩

  have ne : ∀ z ∈ s, z ≠ 1 := by
    simp only [s,Finset.mem_image]
    rintro _ ⟨p,hp,rfl⟩
    exact E.ratio_ne hu p hp
  obtain ⟨N,hN,m,a,inj,kill⟩ := sparse s hs ne
  exact ⟨N,hN.trans (Nat.add_le_add_right Finset.card_image_le _),m,a,inj,
    fun p hp => kill _ (Finset.mem_image_of_mem _ hp)⟩

variable [Fintype I]

theorem sparse_target (hu : Injective u) (i : I) :
    ∃ N ≤ 2 * (Fintype.card I - 1) + 1, ∃ (m : Fin N → ℕ) (a : Blend (Fin N)),
      Injective m ∧ Selects a.w (fun j => m j) u i := by
  simpa only [Edges.kills_single,Edges.single_card] using
    (Edges.single i).sparse_quadrature hu

theorem sparse_common (hu : Injective u) :
    ∃ N ≤ Fintype.card I * (Fintype.card I - 1) + 1,
      ∃ (m : Fin N → ℕ) (a : Blend (Fin N)),
      Injective m ∧ ∀ i, Selects a.w (fun j => m j) u i := by
  simpa only [Edges.kills_full,Edges.full_card] using
    (Edges.full I).sparse_quadrature hu

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
