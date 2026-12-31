module

public import OAI.NumberTheory.Langlands.UnipQ
public import OAI.NumberTheory.Langlands.MGL.UnipQ

/-! Measure compatibility used in the global integral factorization theorem. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F]
variable (n : ℕ) (S : Finset (Place F))

def goodOutside : Subgroup (MGL n (Adele F)) where
  carrier := {g | ∀ v ∉ S, eval v g ∈ maxK n v.Comp}
  one_mem' := by intro v _; rw [map_one]; exact (maxK ..).one_mem
  mul_mem' := by
    intro _ _ hg hg' v hv
    rw [map_mul]
    exact (maxK ..).mul_mem (hg v hv) (hg' v hv)
  inv_mem' := by
    intro _ hg v hv
    rw [map_inv]
    exact (maxK ..).inv_mem (hg v hv)

def projG : MGL n (Adele F) →* ∀ v : S, MGL n v.val.Comp :=
  MonoidHom.pi fun v => eval v.val

def evalU (v : Place F) : unip n (Adele F) →* unip n v.Comp :=
  (Blocks.ones n).unipotentMap (Adele.eval v).toRingHom

def projU : unip n (Adele F) →* ∀ v : S, unip n v.val.Comp :=
  MonoidHom.pi fun v => evalU n v.val

structure Projects : Prop where
  isOpen : IsOpen (goodOutside n S : Set (MGL n (Adele F)))
  map_G :
    ((adelHaar n F).restrict (goodOutside n S : Set (MGL n (Adele F)))).map (projG n S) =
      Measure.pi (fun v : S => localHaar n v.val.Comp)
  map_U :
    ((unipHaar n (Adele.haar F)).restrict
      ((unip n (Adele F)).subtype ⁻¹' (goodOutside n S : Set (MGL n (Adele F))))).map (projU n S) =
      Measure.pi (fun v : S => unipHaar n (stdCharacter v.val.Comp).haar)

class Projection (F : Type) [Field F] [NumberField F] : Prop where
  projects (n : ℕ) : ∀ᶠ S : Finset (Place F) in atTop, Projects n S

end OAI.NumberTheory.Langlands.RS
