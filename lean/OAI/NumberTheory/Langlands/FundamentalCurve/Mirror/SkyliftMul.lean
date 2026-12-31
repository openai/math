module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.SkyliftTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mul

/-! Multiplication of snapshots through grading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false


open Tray
variable {σ J : Type} [Fintype J]

section Local
variable {C : Ac.{0}} [Abel C] {X Y A B : C}

/-- Snapshot holds a path. -/
def Snap.has (S : Snap σ X) (f : σ → Mor A X) :=
  ∀ x, S.good (fun t => f t x)

variable [Tensor C]

def Snap.multiplies (S : Snap σ X) (T : Snap σ Y) (U : Snap σ (X ⊗ₒ Y)) :=
  ∀ {A B} {f : σ → Mor A X} {g : σ → Mor B Y}, S.has f → T.has g →
    U.has (fun t => f t ⊗ₐ g t)

/-- Row-by-row. -/
def zip (X Y : C) (J : Type) [Fintype J] : Mor (cols J X ⊗ₒ cols J Y) (cols J (X ⊗ₒ Y)) :=
  stack fun j => row X j ⊗ₐ row Y j

omit [Tensor C] in
lemma Snap.range {S : Snap σ X} {f : σ → Mor A X} (h : S.has f) (e : J → σ) :
    (stack (f ∘ e)).range ≤ S.cut e := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,d⟩ := h x e
  exact (Tray.ext (x:=y) (y:=stack (f ∘ e) x)
    fun j => (d j).trans (row_stack (f ∘ e) j x).symm) ▸ hy


variable [TensorRightExact C]

lemma Snap.byZip {S : Snap σ X} {T : Snap σ Y} {U : Snap σ (X ⊗ₒ Y)}
    (h : ∀ {J : Type} [Fintype J] (e : J → σ),
      (zip X Y J).Sends ((S.cut e).tensor (T.cut e)) (U.cut e)) :
    S.multiplies T U := by
  intro A B f g hf hg x J _ e
  have le : (stack (f ∘ e) ⊗ₐ stack (g ∘ e)).range ≤ (S.cut e).tensor (T.cut e) := by
    rw [Mor.range_tensor]
    exact Sb.tensor_mono (Snap.range hf _) (Snap.range hg _)
  refine ⟨_,h e (le ⟨x,rfl⟩),fun j => ?_⟩
  rw [← Mor.seq_apply, zip, stack, Pack.lift_proj,
    ← Mor.seq_apply,tMap_seq_tMap]
  simp [stack,row]

lemma Tape.multiplies.zip {S : Tape σ X} {T : Tape σ Y} {U : Tape σ (X ⊗ₒ Y)}
    (h : S.multiplies T U) (e : J → σ) :
    (zip X Y J).Sends ((Tray.sample S e).tensor (Tray.sample T e)) (Tray.sample U e) := by
  rw [Tray.sample,Tray.sample,Tape.sample,Tape.sample,←Mor.range_tensor]
  rintro _ ⟨x,rfl⟩
  refine Tray.mem.mpr ⟨_,h x,fun j => ?_⟩
  rw [←Mor.seq_apply, row, Mirror.zip, stack, Pack.lift_proj,
    ←Mor.seq_apply,tMap_seq_tMap,row,row,Tape.scan_proj,Tape.scan_proj]

end Local


variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

namespace Skylift

variable {ν : I → Type} [∀ i, Fintype (ν i)] [∀ i, LinearOrder (ν i)]
variable {X Y : I → C} {A B : D}
variable (s : Skylift h κ X A) (t : Skylift h ν Y B)


lemma zip_goes (J : Type) [Fintype J] :
    ((s.list J).pair (t.list J)).Goes ((s.pair t).list J)
      (fun _ => zip _ _ J) (zip _ _ J) :=
  goes_lift _ _ (fun j => (s.goes_row j).tensor (t.goes_row j))

lemma total_mul [TensorRightExact D]
    {S : ∀ i, Tape σ (X i)} {T : ∀ i, Tape σ (Y i)}
    {W : ∀ i, Tape σ (X i ⊗ₒ Y i)}
    (h : ∀ i, (S i).multiplies (T i) (W i)) :
    (s.total S).multiplies (t.total T) ((s.pair t).total W) := by
  apply Snap.byZip
  intro J _ e
  simp only [total]
  rw [←land_pair]
  exact (s.zip_goes t J).sends (fun i => (h i).zip e)

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
