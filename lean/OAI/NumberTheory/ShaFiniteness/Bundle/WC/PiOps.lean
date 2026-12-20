module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.PiAux

/-!
# Fees and synchronization for finite sums
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {v : V} {A B : W.Bundle}


theorem Fee.sum {ι : Type*} {s : Finset ι} {f : ι → A.obj ⟶ₒ B.obj} {k : ι → ℝ}
    (h : ∀ i ∈ s, A.Fee B (f i) (k i)) :
    A.Fee B (∑ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.integral_zero B
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem Integral.sum {ι : Type*} {s : Finset ι} {f : ι → A.obj ⟶ₒ B.obj}
    (h : ∀ i ∈ s, A.Integral B (f i)) :
    A.Integral B (∑ i ∈ s, f i) := by
  simpa using Fee.sum (k := fun _ => 0) h

theorem Sync.sum {ι : Type*} {s : Finset ι} {f : ι → A.obj ⟶ₒ B.obj}
    {k : ι → A.loc v ⟶ₜ B.loc v}
    (h : ∀ i ∈ s, A.Sync B (f i) v (k i)) :
    A.Sync B (∑ i ∈ s, f i) v (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (A.spec_zero B v).sync
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2)

variable {ι : Type} {D D' : ι → W.Bundle}

theorem Fee.pi [Fintype ι] {f : ∀ i, A.obj ⟶ₒ (D i).obj} {k : ι → ℝ}
    (h : ∀ i, A.Fee (D i) (f i) (k i)) :
    A.Fee (Bundle.pi D) (Obj.Hom.pi f) (∑ i, k i) := by
  classical
  rw [Obj.Hom.pi_eq_sum]
  refine Fee.sum fun i _ => ?_
  simpa using! Fee.comp (integral_single D i) (h i)

theorem Fee.piMap [Fintype ι] {f : ∀ i, (D i).obj ⟶ₒ (D' i).obj} {k : ι → ℝ}
    (h : ∀ i, (D i).Fee (D' i) (f i) (k i)) :
    (Bundle.pi D).Fee (Bundle.pi D') (Obj.Hom.piMap f) (∑ i, k i) := by
  refine Fee.pi fun i => ?_
  simpa using! Fee.comp (h i) (integral_eval D i)

theorem Fee.of_single [Fintype ι] [DecidableEq ι]
    {f : (Bundle.pi D).obj ⟶ₒ B.obj} {k : ι → ℝ}
    (h : ∀ i, (D i).Fee B (f.comp (Obj.single (fun i => (D i).obj) i)) (k i)) :
    (Bundle.pi D).Fee B f (∑ i, k i) := by
  rw [← Obj.Hom.sum_comp_single f]
  refine Fee.sum fun i _ => ?_
  simpa using! Fee.comp (h i) (integral_eval D i)

theorem Integral.pi [Finite ι] {f : ∀ i, A.obj ⟶ₒ (D i).obj}
    (h : ∀ i, A.Integral (D i) (f i)) :
    A.Integral (Bundle.pi D) (Obj.Hom.pi f) := by
  let := Fintype.ofFinite ι
  simpa using Fee.pi (k := fun _ => 0) h

theorem Integral.piMap [Finite ι] {f : ∀ i, (D i).obj ⟶ₒ (D' i).obj}
    (h : ∀ i, (D i).Integral (D' i) (f i)) :
    (Bundle.pi D).Integral (Bundle.pi D') (Obj.Hom.piMap f) := by
  let := Fintype.ofFinite ι
  simpa using Fee.piMap (k := fun _ => 0) h

theorem Integral.of_single [Finite ι] [DecidableEq ι]
    {f : (Bundle.pi D).obj ⟶ₒ B.obj}
    (h : ∀ i, (D i).Integral B (f.comp (Obj.single (fun i => (D i).obj) i))) :
    (Bundle.pi D).Integral B f := by
  let := Fintype.ofFinite ι
  simpa using Fee.of_single (k := fun _ => 0) h

theorem Sync.pi [Finite ι] {f : ∀ i, A.obj ⟶ₒ (D i).obj}
    {g : ∀ i, A.loc v ⟶ₜ (D i).loc v}
    (h : ∀ i, A.Sync (D i) (f i) v (g i)) :
    A.Sync (Bundle.pi D) (Obj.Hom.pi f) v (Tower.Hom.pi g) := by
  classical
  let := Fintype.ofFinite ι
  rw [Obj.Hom.pi_eq_sum, Tower.Hom.pi_eq_sum]
  exact Sync.sum fun i _ => Sync.comp (spec_single D i v).sync (h i)

theorem Sync.piMap [Finite ι] {f : ∀ i, (D i).obj ⟶ₒ (D' i).obj}
    {g : ∀ i, (D i).loc v ⟶ₜ (D' i).loc v}
    (h : ∀ i, (D i).Sync (D' i) (f i) v (g i)) :
    (Bundle.pi D).Sync (Bundle.pi D') (Obj.Hom.piMap f) v (Tower.Hom.piMap g) :=
  Sync.pi fun i => Sync.comp (h i) (spec_eval D i v).sync

theorem Sync.of_single [Finite ι] [DecidableEq ι]
    {f : (Bundle.pi D).obj ⟶ₒ B.obj} {g : (Bundle.pi D).loc v ⟶ₜ B.loc v}
    (h : ∀ i, (D i).Sync B (f.comp (Obj.single (fun i => (D i).obj) i)) v
      (g.comp (Tower.single (fun i => (D i).loc v) i))) :
    (Bundle.pi D).Sync B f v g := by
  let := Fintype.ofFinite ι
  rw [← Obj.Hom.sum_comp_single f, ← Tower.Hom.sum_comp_single g]
  exact Sync.sum fun i _ => Sync.comp (h i) (spec_eval D i v).sync

theorem red_pi [Finite ι] (D : ι → W.Bundle) (X : ∀ i, (D i).obj.Cut) (v) :
    (pi D).red v (Cut.pi X) = Tower.Sub.pi (fun i => (D i).red v (X i)) := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro y hy
    exact Tower.Sub.mem_pi.mpr fun i =>
      (spec_eval D i v).sync.carries (Cut.eval_map_pi X i).le hy
  · intro y hy
    rw [← Tower.sum_single y]
    apply ((Bundle.pi D).red v (Cut.pi X)).sg.sum_mem
    intro i _
    apply (spec_single D i v).sync.carries _ (Tower.Sub.mem_pi.mp hy i)
    refine Obj.Hom.map_le.mpr fun x hx => Cut.mem_pi.mpr fun j => ?_
    rcases eq_or_ne j i with rfl|hne
    · rwa [Obj.single_apply_same]
    · rw [Obj.single_apply_of_ne hne]
      exact (X j).sg.zero_mem

end WC.Bundle

end OAI.NumberTheory.ShaFiniteness
