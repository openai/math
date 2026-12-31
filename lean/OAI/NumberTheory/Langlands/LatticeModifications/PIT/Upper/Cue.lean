module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.DG.Slice
public import OAI.NumberTheory.Langlands.DG.Scope

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program cpx

/-- Tail relative to a source. -/
def Beyond (s : Word e) (p : e.Packet) :=
  positiveGap e.head s.tag p.val.tag

namespace Cue

open CategoryTheory.Langlands

variable (X : (cpx e.Packet).Obj)

lemma has_layer (n : ℤ) : ∃ J : Fidx, ∃ i : J → X.idx, Enumerates X n i := by
  let S := {i : X.idx // X.shift i = n}
  let f := (Fintype.equivFin S).symm
  refine ⟨.fin _, fun j => (f j).val, ⟨Subtype.val_injective.comp f.injective,
    fun j => (f j).property,fun k h => ?_⟩⟩
  obtain ⟨j,u⟩ := f.surjective ⟨k,h⟩
  exact ⟨j,congrArg Subtype.val u⟩

def layer (n) := (has_layer X n).choose

def cell (n) : layer X n → X.idx :=
  (has_layer X n).choose_spec.choose

lemma enumeration (n) : Enumerates X n (cell X n) :=
  (has_layer X n).choose_spec.choose_spec

variable (s : Word e) (f : ∀ i, s.pkt ⟶ X.cell i)

@[instance_reducible]
def cue : Challenge M s.toTerm where
  src := layer X 1
  tgt := layer X 0
  port j := (X.cell (cell X 1 j)).val
  dest k := (X.cell (cell X 0 k)).val
  via j k := e.program.rep (X.d (cell X 1 j) (cell X 0 k))
  aim k := e.program.rep (f (cell X 0 k))

@[instance_reducible]
def follow : (cue X s f).Next where
  idx := layer X (-1)
  dest j := (X.cell (cell X (-1) j)).val
  map k j := e.program.rep (X.d (cell X 0 k) (cell X (-1) j))

lemma valid (c : Cover X (Beyond s)) : (cue X s f).Valid e where
  start := s.ok
  port _ := ⟨(X.cell _).ok,c _⟩
  dest _ := ⟨(X.cell _).ok,c _⟩
  via _ _ := e.program.go_rep _
  aim k := e.program.go_rep (f (cell X 0 k))

lemma next_ok (c : Cover X (Beyond s)) : (follow X s f).OK e where
  dest _ := ⟨(X.cell _).ok,c _⟩
  map _ _ := e.program.go_rep _

end Cue

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
