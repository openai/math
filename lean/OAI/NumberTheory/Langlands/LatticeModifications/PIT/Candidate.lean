module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ShortCube
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace PIT
open Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

namespace Loom

variable {L : Loom M D ι} {n : ℕ} {c : Convoy M D n}

lemma Candidate.runs (h : L.Candidate c) : L.program.Runs c.board where
  ok := h.ok
  go d := .invited ⟨.convoy c h d,h.legal d⟩
  comm := {
    id v := by
      filter_upwards [h.sound] with i s j
      unfold MX.val MX.id Convoy.board Mat.id
      dsimp only
      congr 1
      funext k
      rw [(s k).1.id,Ent.wl_id]
    seq d e := by
      filter_upwards [h.sound] with i s j
      unfold MX.seq MX.val Convoy.board
      dsimp only
      rw [Mat.rows_seq_rows]
      congr 1
      funext k
      rw [← (s k).1.seq j d e, Ent.wl_seq]
      rfl
  }

lemma Candidate.tile (h : L.Candidate c) : L.program.Tile c.board :=
  .root h.runs (.inr (.inl ⟨c,h,rfl⟩))

end Loom


namespace Program
variable {U : UFrame I} {P : Program M U D ι}

@[instance_reducible] def zeroBoard (p : P.Packet) : Board M D 0 :=
  ⟨fun _ => p.val, fun _ => .id _ _⟩

lemma zeroBoard_runs (p : P.Packet) : P.Runs (zeroBoard p) where
  ok _ := p.ok
  go _ := .id _
  comm := ⟨fun _ => .refl _, fun _ _ =>
    show ((MX.id _ _).seq _).Same _ _ from by rw [MX.id_seq]; exact .refl _⟩

end Program
open Program

lemma Loom.zero_of_rank [RoofLaw] (L : Loom M D ι) (p : L.program.Packet)
    (z : L.program.test.rank p = 0) :
    IsZero (L.program.test.gen.obj p) :=
  have t : L.program.Tile (zeroBoard p) := .root (zeroBoard_runs p) (.inl ⟨rfl,z⟩)
  L.program.test.zero_of_null_cube _ (L.program.test.null_of_rel (t.rel (zeroBoard_runs p))) ⊥

end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
