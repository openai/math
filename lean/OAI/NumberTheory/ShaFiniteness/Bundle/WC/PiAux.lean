module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Basic

/-!
# Finite sums: decomposition in the cold and hot categories
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower


namespace Tower

variable {H : Stage} {M : H.Motion} {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Tower M}

theorem sum_single (x : Tower.pi A) : ∑ i, Tower.single A i (x i) = x := by
  funext i
  change Tower.eval A i (∑ j, Tower.single A j (x j)) = x i
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

variable {B : Tower M}

theorem Hom.pi_eq_sum (f : ∀ i, B ⟶ₜ A i) :
    Tower.Hom.pi f = ∑ i, (Tower.single A i).comp (f i) := by
  refine Tower.Hom.ext fun x => ?_
  rw [Tower.Hom.sum_apply]
  exact (Tower.sum_single (Tower.Hom.pi f x)).symm

theorem Hom.sum_comp_single (f : Tower.pi A ⟶ₜ B) :
    ∑ i, (f.comp (Tower.single A i)).comp (Tower.eval A i) = f := by
  refine Tower.Hom.ext fun x => ?_
  rw [Tower.Hom.sum_apply]
  simpa [map_sum] using congrArg f (Tower.sum_single x)

end Tower

namespace Stage.Obj

variable {C : Stage} {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → C.Obj}

variable {B : C.Obj}

theorem Hom.pi_eq_sum (f : ∀ i, B ⟶ₒ A i) :
    Obj.Hom.pi f = ∑ i, (Obj.single A i).comp (f i) := by
  refine Obj.Hom.ext fun x => ?_
  rw [Obj.Hom.sum_apply]
  exact (Obj.sum_single (Obj.Hom.pi f x)).symm

theorem Hom.sum_comp_single (f : C.pi A ⟶ₒ B) :
    ∑ i, (f.comp (Obj.single A i)).comp (Obj.eval A i) = f := by
  refine Obj.Hom.ext fun x => ?_
  rw [Obj.Hom.sum_apply]
  simpa [map_sum] using congrArg f (Obj.sum_single x)

end Stage.Obj

end OAI.NumberTheory.ShaFiniteness
