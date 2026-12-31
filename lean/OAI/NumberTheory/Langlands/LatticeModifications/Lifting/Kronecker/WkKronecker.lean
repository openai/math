module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kronecker.LiftingKronecker

/-!
# Projections from Kronecker shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Kronecker

open Wk

variable {A C D : Ac.{0}} [Tensor A] {S : ActionA C A} {T : ActionA D A} {ι : Type}

@[instance_reducible]
def tail : AF (Wk S T) (Wk (action (ι := ι) S) T) where
  obj F := ⟨src.seq (af F), fun p a => move F (src p) a,
    fun f => square F (src.map f)⟩
  map t := Wk.mk (fun p => app t (src p)) (fun f => nat t (src.map f))
    (fun p => over t (src p))
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible]
def head : AF (Wk S T) (Wk (action (ι := ι) S) T) where
  obj F := ⟨tgt.seq (af F), fun p a => move F (tgt p) a,
    fun f => square F (tgt.map f)⟩
  map t := Wk.mk (fun p => app t (tgt p)) (fun f => nat t (tgt.map f))
    (fun p => over t (tgt p))
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def link (F : Wk S T) (i : ι) : Mor (tail (ι := ι) F) (head F) :=
  Wk.mk (fun p => (af F).map (edge p i))
    (fun f => by
      change (af F).map _ ≫ₐ _ = _ ≫ₐ (af F).map _
      rw [← AF.map_seq, ← AF.map_seq, comm])
    (fun p a => square F (edge p i) (aid a))

end Kronecker
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
