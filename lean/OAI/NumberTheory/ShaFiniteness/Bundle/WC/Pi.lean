module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.PiDegree
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-!
# Finite product API

* `Fee`, `Integral`, `Spec`, `Sync` lemmas `.pi`, `.piMap`, `.of_single`, `.sum`
* `red_pi`, `deg_pi`, `mass_pi`, `Neutral.pi`, `Semistable.pi`

-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {v : V} {A B : W.Bundle}


theorem Spec.sum {ι : Type*} {s : Finset ι} {f : ι → A.obj ⟶ₒ B.obj}
    {k : ι → A.loc v ⟶ₜ B.loc v}
    (h : ∀ i ∈ s, A.Spec B (f i) v (k i)) :
    A.Spec B (∑ i ∈ s, f i) v (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (A.spec_zero B v)
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2)

variable {ι : Type} {D D' : ι → W.Bundle}

theorem Spec.pi [Finite ι] {f : ∀ i, A.obj ⟶ₒ (D i).obj}
    {g : ∀ i, A.loc v ⟶ₜ (D i).loc v}
    (h : ∀ i, A.Spec (D i) (f i) v (g i)) :
    A.Spec (Bundle.pi D) (Obj.Hom.pi f) v (Tower.Hom.pi g) := by
  classical
  let := Fintype.ofFinite ι
  rw [Obj.Hom.pi_eq_sum, Tower.Hom.pi_eq_sum]
  exact Spec.sum fun i _ => Spec.comp (spec_single D i v) (h i)

theorem Spec.piMap [Finite ι] {f : ∀ i, (D i).obj ⟶ₒ (D' i).obj}
    {g : ∀ i, (D i).loc v ⟶ₜ (D' i).loc v}
    (h : ∀ i, (D i).Spec (D' i) (f i) v (g i)) :
    (Bundle.pi D).Spec (Bundle.pi D') (Obj.Hom.piMap f) v (Tower.Hom.piMap g) :=
  Spec.pi fun i => Spec.comp (h i) (spec_eval D i v)

theorem Spec.of_single [Finite ι] [DecidableEq ι]
    {f : (Bundle.pi D).obj ⟶ₒ B.obj} {g : (Bundle.pi D).loc v ⟶ₜ B.loc v}
    (h : ∀ i, (D i).Spec B (f.comp (Obj.single (fun i => (D i).obj) i)) v
      (g.comp (Tower.single (fun i => (D i).loc v) i))) :
    (Bundle.pi D).Spec B f v g := by
  let := Fintype.ofFinite ι
  rw [← Obj.Hom.sum_comp_single f, ← Tower.Hom.sum_comp_single g]
  exact Spec.sum fun i _ => Spec.comp (h i) (spec_eval D i v)

end WC.Bundle

end OAI.NumberTheory.ShaFiniteness
