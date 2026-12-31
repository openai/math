module

public import OAI.NumberTheory.Langlands.Recording.Console.Plug
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-! Socket for any copying geometry. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {C : Ac.{0}} {J : Type} [Finite J]

theorem copylen [Abel C] [Measured C] {X : C}
    (p : BiproData (fun _ : J => X)) : len C p.obj = Nat.card J * len C X := by
  let := Fintype.ofFinite J
  rw [(len C).iso p.iso, Length.apply_bipro]
  simp [Nat.card_eq_fintype_card]

variable [Tensor C]

def pins (C : Ac.{0}) [Tensor C] (J : Type) [Finite J] :=
  biproData (fun _ : J => tUnit C)

theorem pins_pos [Nonempty J] [Abel C] [Measured C] [TensorMeasured C] :
    0 < len C (pins C J).obj := by
  rw [copylen,len_tUnit]
  exact mul_pos (by exact_mod_cast Nat.card_pos) zero_lt_one

def socket (J : Type) [Finite J] (X : C) : BiproData (fun _ : J => X) :=
  ((tLeft X).mapBipro (pins C J)).replace fun _ => (tRUnit X).symm

variable {X : C} (p : BiproData (fun _ : J => X))

def jack : IsoA p.obj (X ⊗ₒ (pins C J).obj) :=
  p.iso.trans (socket J X).iso.symm

theorem jack_inc (j : J) :
    fuse (tRUnit X).symm (jack p) (aid _) ((pins C J).incl j) = p.incl j := by
  rw [fuse, ← Mor.seq_assoc]
  change (socket J X).incl j ≫ₐ (socket J X).iso.hom ≫ₐ p.iso.inv = _
  rw [← Mor.seq_assoc,BiproData.incl_iso_hom,BiproData.incl_iso_inv]

theorem jack_proj (j : J) :
    fuse (jack p) (tRUnit X).symm (aid _) ((pins C J).proj j) = p.proj j := by
  change (p.iso.hom ≫ₐ (socket J X).iso.inv) ≫ₐ (socket J X).proj j = _
  rw [Mor.seq_assoc,BiproData.iso_inv_proj,BiproData.iso_hom_proj]

end OAI.NumberTheory.Langlands.Recording.Console
