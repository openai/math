module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Gate
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.QC.Line.Framing

/-!
# Witt-witness gate for a stave
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

private theorem framed {k ι : Type} [CommRing k] [Finite ι] {X : Space k} [IsScheme X]
    (L : ι → Line X) (t : X.Pt) :
    ∃ c : Chart X, t ∈ c.range ∧ Nonempty (∀ i, (L i).Frame c.x) := by
  obtain ⟨A,x,hx,p,rfl⟩ := IsScheme.exists_chart t
  have h := DSpace.LocallyNonempty.pi fun i => (L i).locallyNonempty_frames
  obtain ⟨s,hs,hb⟩ := (h x p).exists_away
  obtain ⟨q,hq⟩ := exists_primeMap_toAway hs
  refine ⟨⟨_,_,hx.away s⟩, ⟨q,?_⟩, hb⟩
  exact (point_map ..).trans (congrArg (point x) hq)

variable {p n d : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

namespace Ribbon

variable {w : Stave s d} [IsScheme X]

/-- A gate for the failure locus of each would-be witness, with values in
the line quotients of the unit steps. -/
theorem flute (hw : w.Starts) (v : Fin d → Witness.Vec p n k) :
    Gate p w.tone (fun x => ¬ Witness.Good ((w.atPt x).v (Fin.last d)) v) := by
  refine ⟨fun x z i => w.Note x i (air _ v z), fun _ _ _ _ _ => Note.unique, ?_, ?_⟩
  · intro x
    simp only [Witness.Good]
    push Not
    refine exists_congr fun z => ?_
    rw [note_all (hw.slot ..), air_k]
    exact and_comm
  · intro q
    obtain ⟨c,hq,⟨e⟩⟩ := framed w.tone q
    have : IsPerfect p X := PerfectLocal.isPerfect p
    have : PerfectRing c.A p := c.perfectRing p
    obtain ⟨t,-⟩ := Tune.exists_of_frame e
    obtain ⟨f,hf,h⟩ := score v hw t
    exact ⟨c,t.e,f,hq,hf,fun x φ g z i => (h x φ g z).note i⟩

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
