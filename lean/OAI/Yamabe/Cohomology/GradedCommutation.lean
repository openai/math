module
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import OAI.Yamabe.Cohomology.CupHomotopy
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.BilinearMap

namespace OAI

/-!
# Graded commutation of the cup product

Descend the raw cup-1 product to Alexander-Spanier cochains. This homotopy
works on arbitrary (even nonhomogeneous) elements, is natural, and respects
supports. In particular it proves graded commutativity for cohomology.
-/

namespace Yamabe.Cohomology.AlexanderSpanier

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma swap_germ {a b a' b' : TupleCochain X} {x : X}
    (h : TupleCochain.GermEq x a a') (k : TupleCochain.GermEq x b b') :
    TupleCochain.GermEq x (TupleCochain.cupOne a b) (TupleCochain.cupOne a' b') := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,k⟩ := k
  refine ⟨s ∩ t, Filter.inter_mem hs ht, ?_⟩
  rw [TupleCochain.Agrees, TupleCochain.pull_cupOne, TupleCochain.pull_cupOne]
  rw [h.mono (Set.inter_subset_left (t := t)), k.mono (Set.inter_subset_right (s := s))]

public section

namespace cochainComplex

/-- A bilinear homotopy witnessing graded commutativity. -/
def swap : cochainComplex X →ₗ[ℚ] cochainComplex X →ₗ[ℚ] cochainComplex X :=
  LinearMap.mk₂ ℚ (fun a b => of (TupleCochain.cupOne (representative a) (representative b)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem swap_of (a b : TupleCochain X) :
    swap (of a) (of b) = of (TupleCochain.cupOne a b) :=
  of_eq.mpr fun x => swap_germ (of_eq.mp (of_rep _) x) (of_eq.mp (of_rep _) x)

theorem pull_swap (f : C(X,Y)) (a b : cochainComplex Y) :
    pull f (swap a b) = swap (pull f a) (pull f b) := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [swap_of, pull_of, pull_of, pull_of, swap_of, TupleCochain.pull_cupOne]

theorem d_swap (a b : cochainComplex X) :
    (cochainComplex X).d (swap a b) + swap ((cochainComplex X).d a) b + swap (σ a) ((cochainComplex X).d b) =
    a*b - b*a + (1/2:ℚ) • ((b - σ b)*(a - σ a)) := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [swap_of, d_of, d_of, swap_of, σ_of, d_of, swap_of, σ_of]
  rw [← map_add, ← map_add, TupleCochain.d_cupOne, map_add, map_sub, map_mul, map_mul,
    map_smul, map_mul, map_sub, map_sub]

theorem d_swap_graded {m n : ℤ} {a b : cochainComplex X} (ha : (cochainComplex X).HasDegree m a)
    (hb : (cochainComplex X).HasDegree n b) :
    (cochainComplex X).d (swap a b) + swap ((cochainComplex X).d a) b + swap (σ a) ((cochainComplex X).d b) =
    a*b - (-1:ℚ)^(m*n) • (b*a) := by
  rw [d_swap, ha.σ_eq, hb.σ_eq]
  rcases Int.even_or_odd m with h|h
  · rw [h.neg_one_zpow, (h.mul_right n).neg_one_zpow]
    simp
  rcases Int.even_or_odd n with k|k
  · rw [k.neg_one_zpow, (k.mul_left m).neg_one_zpow]
    simp
  rw [h.neg_one_zpow, k.neg_one_zpow, (h.mul k).neg_one_zpow,
    neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_mul, mul_add]
  module

theorem d_swap_closed {m n : ℤ} {a b : cochainComplex X} (ha : (cochainComplex X).HasDegree m a)
    (hb : (cochainComplex X).HasDegree n b)
    (hda : (cochainComplex X).d a = 0) (hdb : (cochainComplex X).d b = 0) :
    (cochainComplex X).d (swap a b) = a*b - (-1:ℚ)^(m*n) • (b*a) := by
  simpa [hda,hdb] using d_swap_graded ha hb

end cochainComplex

theorem GermEq.swap {a a' b b' : cochainComplex X} {x : X}
    (h : GermEq x a a') (k : GermEq x b b') :
    GermEq x (cochainComplex.swap a b) (cochainComplex.swap a' b') := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  induction a' using cochainComplex.induction with | of a' =>
  induction b' using cochainComplex.induction with | of b' =>
  rw [cochainComplex.swap_of, cochainComplex.swap_of, of_iff]
  exact swap_germ (of_iff.mp h) (of_iff.mp k)

theorem cochainComplex.supp_swap (a b : cochainComplex X) : supp (swap a b) ⊆ supp a ∩ supp b :=
  Set.subset_inter
    (Set.compl_subset_compl.mp fun _ hx =>
      notMem_supp.mpr (by simpa using (notMem_supp.mp hx).swap (GermEq.refl (a := b))))
    (Set.compl_subset_compl.mp fun _ hx =>
      notMem_supp.mpr (by simpa using (GermEq.refl (a := a)).swap (notMem_supp.mp hx)))

namespace H

theorem graded_comm {m n : ℤ} {a b : H X} (ha : (cochainComplex X).ClassHasDegree m a)
    (hb : (cochainComplex X).ClassHasDegree n b) :
    a*b = (-1:ℚ)^(m*n) • (b*a) := by
  obtain ⟨a,pa,da,rfl⟩ := ha.rep
  obtain ⟨b,pb,db,rfl⟩ := hb.rep
  rw [← sub_eq_zero, ← cochainComplex.cl_mul da db, ← cochainComplex.cl_mul db da, ← map_smul, ← map_sub,
    ← cochainComplex.d_swap_closed pa pb da db, RationalComplex.cl_d]

theorem super_comm (a b : H X) :
    a*b - b*a + (1/2:ℚ) • ((b - σ b)*(a - σ a)) = 0 := by
  obtain ⟨a,ha,rfl⟩ := (cochainComplex X).cl_surjective a
  obtain ⟨b,hb,rfl⟩ := (cochainComplex X).cl_surjective b
  have ka : (cochainComplex X).d (a - cochainComplex.σ a) = 0 := by rw [map_sub, cochainComplex.d_σ, ha]; simp
  have kb : (cochainComplex X).d (b - cochainComplex.σ b) = 0 := by rw [map_sub, cochainComplex.d_σ, hb]; simp
  rw [σ_cl ha, σ_cl hb, ← map_sub, ← map_sub, ← cochainComplex.cl_mul ha hb, ← cochainComplex.cl_mul hb ha,
    ← cochainComplex.cl_mul kb ka, ← map_sub, ← map_smul, ← map_add, ← cochainComplex.d_swap, ha, hb]
  simp

theorem commute {a : H X} (ha : σ a = a) (b : H X) : Commute a b := by
  have h := super_comm a b
  rw [ha,sub_self,mul_zero,smul_zero,add_zero] at h
  exact sub_eq_zero.mp h

end H

end
end
end Yamabe.Cohomology.AlexanderSpanier

end OAI
