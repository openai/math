module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Cube
open scoped Ac




/-- A cost object on cuts commuting with exact fusion. -/
structure Meter (K : Type*) where
  test {C : Ac.{0}} [Abel C] {x : C} : (K → Sb x) → C
  fuse {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    {D : Ac.{0}} [Abel D] {F : Fuse C D} {X : ∀ i, C i} {x : D} {a : F.Seam X x}
    (S : ∀ i, K → Sb (X i)) (T : K → Sb x) :
    (∀ k, a.Cut (fun i => S i k) (T k)) →
       Nonempty (F.Seam (fun i => test (S i)) (test T))

variable {K : Type*}

@[instance_reducible]
def Meter.short (h l : K) : Meter K where
  test T := (T h).defect (T l)
  fuse _ _ t := ⟨⟨((t h).defect_iso (t l)).some⟩⟩

@[instance_reducible]
def Meter.long {n : ℕ} (h l : Vtx n → K) (k : ℕ) : Meter K where
  test T := gap _ (fun _ _ _ => aid _) (T ∘ h) (T ∘ l) k
  fuse := by
    intro I C _ D _ F X x a S T t
    exact ⟨⟨(Fuse.Seam.gap_iso (X := fun i _ => X i) (x := fun _ => x)
      (h := T ∘ h) (l := T ∘ l) (E := fun _ _ _ _ => aid _) (e := fun _ _ _ => aid _)
      (H := fun i => S i ∘ h) (L := fun i => S i ∘ l)
      (fun _ => a) (fun _ _ _ => a.aid_arrow)
      (fun v => t (h v)) (fun v => t (l v)) k).some⟩⟩

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {D : Ac.{0}} [Abel D] {F : Fuse C D} {X Y : ∀ i, C i}

/-- Commutation of the cost after inserts which are fused invertible. -/
lemma Meter.conjugate (g : Meter K) {f : ∀ i, Mor (X i) (Y i)}
    (S : ∀ i, K → Sb (X i)) (v : (F.map f).IsIso) :
    Nonempty (IsoA (F.obj (fun i => g.test (S i)))
      (F.obj (fun i => g.test (fun k => (f i).push (S i k))))) := by
  let T (i : I) k := (f i).push (S i k)
  let t k := F.cut (fun i => T i k)
  let a : F.Seam X (F.obj Y) := ⟨v.iso⟩
  obtain ⟨b⟩ := g.fuse (a := a) S t fun k => by
    show (F.map f).push _ = _
    exact (((F.arrow_map f).push (F.cut_cut _)).eq (F.cut_cut _))
  obtain ⟨c⟩ := g.fuse (a := F.link Y) T t (fun _ => F.cut_cut _)
  exact ⟨b.iso.trans c.iso.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
