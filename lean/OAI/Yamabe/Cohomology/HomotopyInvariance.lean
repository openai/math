module
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import OAI.Yamabe.Cohomology.IntervalSlant
public import Mathlib.Topology.Homotopy.Contractible

namespace OAI

/-!
# Slant product, homotopy invariance

Absolute cohomology is homotopy invariant (`H.pull_homotopic`), and we
exhibit a natural cochain homotopy with support control.
-/

namespace Yamabe.Cohomology.AlexanderSpanier

noncomputable section

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma slant_germ {a b : TupleCochain (I × X)} {x : X}
    (h : ∀ t, TupleCochain.GermEq (t,x) a b) :
    TupleCochain.GermEq x (TupleCochain.slant a) (TupleCochain.slant b) := by
  have ha (t : I) : ∃ s ∈ nhds (t,x), (a-b).vanish s := by
    obtain ⟨s, hs, hh⟩ := h t
    exact ⟨s, hs, fun y hy l hl => sub_eq_zero.mpr (TupleCochain.agrees_iff.mp hh y hy l hl)⟩
  obtain ⟨s,hs,hh⟩ := TupleCochain.vanish_slant_nhds ha
  rw [map_sub] at hh
  exact ⟨s, hs, TupleCochain.agrees_iff.mpr fun y hy l hl => sub_eq_zero.mp (hh y hy l hl)⟩

public section

namespace cochainComplex

/-- Slant product with the interval. -/
def slant : cochainComplex (I × X) →ₗ[ℚ] cochainComplex X :=
  of.toLinearMap.comp (TupleCochain.slant.comp representative)

theorem slant_of (a : TupleCochain (I × X)) : slant (of a) = of (TupleCochain.slant a) :=
  of_eq.mpr fun x => slant_germ fun t => of_eq.mp (of_rep _) (t,x)

theorem d_slant (a : cochainComplex (I × X)) :
    (cochainComplex X).d (slant a) + slant ((cochainComplex _).d a) =
      pull (.prodMk (.const X 1) (.id X)) a -
      pull (.prodMk (.const X 0) (.id X)) a := by
  induction a using cochainComplex.induction with | of a =>
  rw [slant_of, d_of, d_of, slant_of, pull_of, pull_of, ← map_add, TupleCochain.d_slant, map_sub]
  rfl

theorem p_slant (n : ℤ) (a : cochainComplex (I × X)) :
    (cochainComplex X).p n (slant a) = slant ((cochainComplex _).p (n+1) a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [slant_of, p_of, p_of, slant_of, TupleCochain.slant_p, add_sub_cancel_right]

theorem pull_slant (f : C(X,Y)) (a : cochainComplex (I × Y)) :
    pull f (slant a) = slant (pull (.prodMap (.id I) f) a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [slant_of, pull_of, pull_of, slant_of, TupleCochain.pull_slant]
  rfl

@[simp] theorem slant_pull_snd (a : cochainComplex X) : slant (pull .snd a) = 0 := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, slant_of]
  change of (TupleCochain.slant (TupleCochain.pull Prod.snd a)) = 0
  rw [TupleCochain.slant_pull_snd, map_zero]

theorem d_slant_pull {f g : C(X,Y)} (F : f.Homotopy g) (a : cochainComplex Y) :
    (cochainComplex X).d (slant (pull F.toContinuousMap a)) +
      slant (pull F.toContinuousMap ((cochainComplex Y).d a)) = pull g a - pull f a := by
  rw [← d_pull, d_slant, ← pull_comp, ← pull_comp]
  have h₀ : F.toContinuousMap.comp (.prodMk (.const X 0) (.id X)) = f := by
    ext x; change F (0,x) = f x; simp
  have h₁ : F.toContinuousMap.comp (.prodMk (.const X 1) (.id X)) = g := by
    ext x; change F (1,x) = g x; simp
  rw [h₀, h₁]

end cochainComplex

theorem RationalComplex.HasDegree.slant {n : ℤ} {a : cochainComplex (I × X)}
    (ha : (cochainComplex _).HasDegree n a) :
    (cochainComplex X).HasDegree (n-1) (cochainComplex.slant a) := by
  rw [RationalComplex.HasDegree, cochainComplex.p_slant, sub_add_cancel, ha.eq]

theorem GermEq.slant {x : X} {a b : cochainComplex (I × X)} (h : ∀ t, GermEq (t,x) a b) :
    GermEq x (cochainComplex.slant a) (cochainComplex.slant b) := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [cochainComplex.slant_of, cochainComplex.slant_of, GermEq.of_iff]
  exact slant_germ fun t => GermEq.of_iff.mp (h t)

theorem cochainComplex.supp_slant (a : cochainComplex (I × X)) : supp
    (slant a) ⊆ Prod.snd '' supp a := by
  refine Set.compl_subset_compl.mp fun x hx => notMem_supp.mpr ?_
  rw [← map_zero (cochainComplex.slant (X := X))]
  exact GermEq.slant fun t => notMem_supp.mp fun h => hx ⟨(t,x), h, rfl⟩

namespace H

theorem pull_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (a : H Y) :
    pull f a = pull g a := by
  obtain ⟨F⟩ := h
  obtain ⟨a, ha, rfl⟩ := (cochainComplex Y).cl_surjective a
  rw [pull_cl _ ha, pull_cl _ ha]
  symm
  rw [← sub_eq_zero, ← map_sub, ← cochainComplex.d_slant_pull F, ha]
  simp

theorem eq_smul_point_of_contractible [ContractibleSpace X] (a : H X) (x : X) :
    a = point a x • 1 := by
  obtain ⟨p, h⟩ := id_nullhomotopic X
  have k := pull_homotopic h a
  rw [pull_id, pull_const] at k
  rw [k]
  simp

end H

end
end
end Yamabe.Cohomology.AlexanderSpanier

end OAI
