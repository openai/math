module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.PV.ProdMap

/-!
# Group operations on regular maps to abelian varieties
-/

@[expose] public section
noncomputable section

namespace SAV
namespace PV.Reg

variable {Y : PV} {X : AV} {f g : Y → X}

theorem add (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f + g) :=
  X.reg_add.comp (hf.pair hg)

theorem neg (hf : Y.Reg X f) : Y.Reg X (-f) :=
  X.reg_neg.comp hf

theorem sub (hf : Y.Reg X f) (hg : Y.Reg X g) :
    Y.Reg X (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem zero (Y : PV) (X : AV) : Y.Reg X 0 := const _ _ _

end PV.Reg

namespace AV

/-- The group of regular maps to an AV. -/
def maps (X : AV) (Y : PV) : AddSubgroup (Y → X) where
  carrier := {f | Y.Reg X f}
  add_mem' := PV.Reg.add
  neg_mem' := PV.Reg.neg
  zero_mem' := PV.Reg.zero _ _

end AV

namespace PV.Reg

variable {Y : PV} {X : AV} {f : Y → X}

theorem nsmul (hf : Y.Reg X f) (n : ℕ) :
    Y.Reg X (n • f) :=
  (X.maps Y).nsmul_mem hf n

theorem zsmul (hf : Y.Reg X f) (n : ℤ) :
    Y.Reg X (n • f) :=
  (X.maps Y).zsmul_mem hf n

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (∑ i ∈ s, f i) :=
  (X.maps Y).sum_mem hf

theorem sum_apply {ι : Type*} {s : Finset ι} {f : ι → Y → X}
    (hf : ∀ i ∈ s, Y.Reg X (f i)) :
    Y.Reg X (fun y => ∑ i ∈ s, f i y) := by
  simp_rw [← Finset.sum_apply]
  exact sum hf

end PV.Reg

namespace AV

variable (X : AV)

theorem reg_add_left (x : X) : X.Reg X (fun y => x + y) :=
  (PV.Reg.const X X x).add (PV.Reg.id X)

theorem reg_add_right (x : X) : X.Reg X (fun y => y + x) :=
  (PV.Reg.id X).add (PV.Reg.const X X x)

theorem reg_sub : (X.prod X).Reg X (fun z => z.1 - z.2) :=
  (X.reg_fst X).sub (X.reg_snd X)

theorem reg_nsmul (n : ℕ) : X.Reg X (fun x => n • x) :=
  (PV.Reg.id X).nsmul n

theorem reg_zsmul (n : ℤ) : X.Reg X (fun x => n • x) :=
  (PV.Reg.id X).zsmul n

end AV
end SAV
