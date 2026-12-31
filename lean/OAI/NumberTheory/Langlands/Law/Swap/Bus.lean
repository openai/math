module

public import OAI.NumberTheory.Langlands.Law.Swap.Defs
import OAI.NumberTheory.Langlands.Port.Repeat

/-! # Arrays of arrays as flat arrays -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap
open scoped Ac

variable {A : Ac.{0}} {H X Y : A}
  {I : Type} [Finite I]

structure Bus (H X : A) where
  cell : Type
  [finite : Finite cell]
  iso : IsoA X (copies cell H)

attribute [instance] Bus.finite

namespace Bus

variable (a : Bus H X)

abbrev flat (I : Type) [Finite I] (H : A) : Bus H (copies I H) :=
  ⟨I,.refl _⟩

abbrev many (I : Type) [Finite I] : Bus H (copies I X) :=
  ⟨I × a.cell,(bipro.iso (fun _ : I => a.iso)).trans
    (bipro.flattenProd (fun _ : I × a.cell => H))⟩

def pin (i : a.cell) : Mor H X := bipro.incl (fun _ => H) i ≫ₐ a.iso.inv
def tap (i : a.cell) : Mor X H := a.iso.hom ≫ₐ bipro.proj _ i

theorem flat_pin (i : I) :
    (flat I H).pin i = bipro.incl (fun _ => H) i :=
  Mor.seq_aid _

theorem flat_tap (i : I) :
    (flat I H).tap i = bipro.proj _ i :=
  Mor.aid_seq _

theorem many_pin (i : I) (j) :
    (a.many I).pin (i,j) = a.pin j ≫ₐ bipro.incl (fun _ => X) i := by
  simp [pin, many, ← Mor.seq_assoc]
  simp

theorem many_tap (i : I) (j) :
    (a.many I).tap (i,j) = bipro.proj _ i ≫ₐ a.tap j := by
  simp [tap, many]

variable [Tensor A]
open Port

def port : Port H X :=
  (rep _ H).trans (ofIso a.iso.symm)

theorem flat_port (I : Type) [Finite I] (H : A) :
    (flat I H).port = rep I H :=
  trans_refl _

theorem many_port (I : Type) [Finite I] :
    (a.many I).port = a.port.trans (rep I X) := by
  unfold port
  rw [trans_assoc, ← rep_array, array_iso, ← rep_chain_prod I a.cell H, trans_assoc, trans_assoc,
    ← ofIso_trans]
  have e :
      (bipro.flattenProd (fun _ : I × a.cell => H)).trans (a.many I).iso.symm =
        bipro.iso (fun _ => a.iso.symm) := by
    exact IsoA.ext (by simp [many])
  rw [e]

def wrap : IsoA X (copies.Reg A a.cell ⊗ₒ H) :=
  a.iso.trans (copies.unfoldReg _ _).symm

theorem wrap_port :
    a.port.trans (ofIso a.wrap) = inr _ _ := by
  have e : ((copies.unfoldReg a.cell H).trans a.iso.symm).trans a.wrap = .refl _ :=
    IsoA.ext (by simp [wrap])
  simp [port, rep, trans_assoc, ← ofIso_trans, e]

end Bus

namespace Syntax

variable [Abel A] [QLinear A] (S : Syntax H)

theorem zero : S.writes 0 := by simpa using S.rat 0
theorem one : S.writes (aid H) := by simpa using S.rat 1

def Sees (a : Bus H X) (U : Sb X) : Prop :=
  S.reads (a.iso.hom.push U)

variable {S} {a : Bus H X} {U V : Sb X}

@[simp] theorem sees_flat (U : Sb (copies I H)) :
    S.Sees (.flat I H) U ↔ S.reads U := by simp [Sees, Bus.flat]

theorem Sees.push (h : S.Sees a U) (b : Bus H Y) (f : Mor X Y)
    (g : ∀ j i, S.writes (a.pin i ≫ₐ f ≫ₐ b.tap j)) :
    S.Sees b (f.push U) := by
  have r := S.push (a.iso.inv ≫ₐ f ≫ₐ b.iso.hom) (by
    simpa only [bipro.entry, Bus.pin, Bus.tap, Mor.seq_assoc] using g) h
  simpa [Sees, ← Mor.seq_push] using r

theorem Sees.pull (h : S.Sees a U) (b : Bus H Y) (f : Mor Y X)
    (g : ∀ j i, S.writes (b.pin i ≫ₐ f ≫ₐ a.tap j)) :
    S.Sees b (f.pull U) := by
  have r := S.pull (b.iso.inv ≫ₐ f ≫ₐ a.iso.hom) (by
    simpa only [bipro.entry, Bus.pin, Bus.tap, Mor.seq_assoc] using g) h
  simpa [Sees, IsoA.push_eq_pull, ← Mor.seq_pull] using r

theorem Sees.inf (h : S.Sees a U) (k : S.Sees a V) : S.Sees a (U ⊓ V) := by
  change S.reads (a.iso.sub _)
  rw [map_inf]
  exact S.inf h k

theorem Sees.sup (h : S.Sees a U) (k : S.Sees a V) : S.Sees a (U ⊔ V) := by
  rw [Sees, Mor.push_sup]
  exact S.sup h k

theorem Sees.bot (a : Bus H X) : S.Sees a ⊥ := by
  rw [Sees, Mor.push_bot]
  exact S.bot _

end Syntax
end OAI.NumberTheory.Langlands.Law.Swap
