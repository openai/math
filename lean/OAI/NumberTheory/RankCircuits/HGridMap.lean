module
public import OAI.NumberTheory.RankCircuits.HGrid

/-!
Internal grid endomorphisms/automorphisms. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open NSA

@[internal] def HGridEnd (n : ℕˢ) : Obj := ★(Grid n →+ Grid n)

@[internal] def HGridAut (n : ℕˢ) : Obj := ★(AddAut (Grid n))

variable {n : ℕˢ}

@[internal] def HGridEnd.eval (f : HGridEnd n) (x : HGrid n) : HGrid n := ★(f x)
@[internal] def HGridAut.eval (f : HGridAut n) (x : HGrid n) : HGrid n := ★(f x)

instance : CoeFun (HGridEnd n) (fun _ => HGrid n → HGrid n) := ⟨HGridEnd.eval⟩
instance : CoeFun (HGridAut n) (fun _ => HGrid n → HGrid n) := ⟨HGridAut.eval⟩

instance : Zero (HGridEnd n) := ⟨★(0)⟩
instance : Add (HGridEnd n) := ⟨fun f g => ★(f + g)⟩
instance : Neg (HGridEnd n) := ⟨fun f => ★(-f)⟩
instance : Sub (HGridEnd n) := ⟨fun f g => ★(f - g)⟩

/-- Additive notation as for `AddAut`: addition = composition. -/
instance : Add (HGridAut n) := ⟨fun f g => ★(f + g)⟩
instance : Zero (HGridAut n) := ⟨★(0)⟩
instance : Neg (HGridAut n) := ⟨fun f => ★(-f)⟩

@[internal] def gridComp (f g : HGridEnd n) : HGridEnd n := ★(f.comp g)

@[internal] def gridEnd (f : HGridAut n) : HGridEnd n := ★(f.toAddMonoidHom)

@[internal] def zscale (k : ℤˢ) : HGridEnd n :=
  ★(k • AddMonoidHom.id (Grid n))

@[simp] theorem zscale_zero : zscale (n:=n) 0 = 0 := by
  standardize; exact zero_smul ℤ (AddMonoidHom.id (Grid n))

theorem zscale_add (k l : ℤˢ) : zscale (n:=n) (k+l) = zscale k + zscale l := by
  standardize; exact add_smul k l (AddMonoidHom.id (Grid n))

theorem gridComp_apply (f g : HGridEnd n) (x : HGrid n) : gridComp f g x = f (g x) := by
  standardize; rfl

theorem gridEnd_apply (f : HGridAut n) (x : HGrid n) : gridEnd f x = f x := by
  standardize; rfl

theorem HGridAut.add_apply (f g : HGridAut n) (x : HGrid n) :
    (f+g) x = f (g x) := by standardize; rfl

theorem HGridEnd.add_apply (f g : HGridEnd n) (x : HGrid n) :
    (f+g) x = f x + g x := by standardize; rfl

end OAI.NumberTheory.RankCircuits.EC
