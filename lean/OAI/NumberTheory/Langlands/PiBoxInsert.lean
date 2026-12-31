module

public import OAI.NumberTheory.Langlands.FRep.PiBoxDefs

/-! Slot endomorphisms. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct
open Module PiTensorProduct

section

variable {k ι : Type*} [Field k] (V : ι → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

variable [DecidableEq ι]

/-- Insert an endomorphism into one slot of a tensor product. -/
def slotEnd (i : ι) : End k (V i) →ₐ[k] End k (⨂[k] i, V i) :=
  AlgHom.ofLinearMap ((mapMultilinear k V V).toLinearMap 1 i)
    (by
      change map (Pi.mulSingle i 1) = _
      rw [Pi.mulSingle_one]
      exact PiTensorProduct.map_one)
    (by
      intro f g
      change map (Pi.mulSingle i (f*g)) = _
      rw [Pi.mulSingle_mul]
      exact PiTensorProduct.map_mul _ _)

theorem slotEnd_def (i : ι) (f : End k (V i)) :
    slotEnd V i f = map (Pi.mulSingle i f) := rfl

theorem slotEnd_commute {i j : ι} (h : i ≠ j) (f : End k (V i)) (g : End k (V j)) :
    Commute (slotEnd V i f) (slotEnd V j g) := by
  rw [slotEnd_def, slotEnd_def]
  unfold Commute SemiconjBy
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  refine congrArg map (funext fun l ↦ ?_)
  obtain rfl|hl := eq_or_ne l i
  · simp [h]
  · simp [hl]

theorem slotEnd_tprod (i : ι) (f : End k (V i)) (x : ∀ i, V i) :
    slotEnd V i f (tprod k x) = tprod k (Function.update x i (f (x i))) := by
  rw [slotEnd_def, map_tprod]
  refine congrArg (tprod k) (funext fun j ↦ ?_)
  obtain rfl|h := eq_or_ne j i
  · simp
  · simp [h]

end

variable {k ι : Type} [Field k] [Finite ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, Group (G i)] (X : ∀ i, FRep k (G i))

theorem FRep.ρ_piBox_mulSingle (i : ι) (g : G i) :
    (piBox X).ρ (Pi.mulSingle i g) = slotEnd (fun i ↦ X i) i ((X i).ρ g) := by
  rw [ρ_piBox, slotEnd_def]
  refine congrArg PiTensorProduct.map (funext fun j ↦ ?_)
  obtain rfl|h := eq_or_ne j i
  · simp
  · simp [h]

end OAI.NumberTheory.Langlands
