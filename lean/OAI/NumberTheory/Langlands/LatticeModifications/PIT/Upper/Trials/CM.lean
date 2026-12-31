module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cert
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cue.CueRead
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cue.Rebound
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reach

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Clearing cycles by trials.
-/

namespace Trials

open Filter cpx
open scoped Topology

variable {flat : Prop} {a : Crew M D}
  (w : a.Sound e flat) (s : Word e)

lemma reversing {X} (d : Cover X (Beyond s)) (x : Cert w s X 0)
    {f} (h : Cycle X 0 s.pkt f) : (Cue.cue X s f).Reversed e flat := by
  apply controls w _ _ (Cue.valid X s f d)
  obtain ⟨A,o,z⟩ := (dom_self w s).and x
  refine ⟨_,Cue.next_ok X s f d,A,o,z.mono ?_⟩
  intro n k x g i j r v
  let b : Trial e a := ⟨_,⟨x,g,rfl⟩,r,v⟩
  exact Cue.solve ((audit w b).toPermit.proper b.x) (k b i j).1 h (k b i j).2

variable [RoofLaw] {c : Course e}

lemma clears (k : c.Basics flat) :
    c.test.ClearsColumns (Beyond s) (Cert w s) s.pkt :=
  fun _ d x _ h => c.test.eq_zero_of_pass h
    (Cue.rebound k w.basic h (reversing w s d x h))

lemma serves (b : e.Basic) (u : c.Rising) : c.test.ResolvesOn (Beyond s) :=
  resolves b u _ ⟨Lab.qr (e.head.lab s.tag),
    fun p d => by unfold Beyond positiveGap; rw [map_sub]; exact d⟩


lemma vanishes (k : c.Basics flat) (u : c.Rising) {X n} (x : Cert w s X (-n)) :
    Subsingleton (c.test.gen.obj s.pkt ⟶ c.test.T.triCat.shift (c.test.q.ob X) n) :=
  (clears w s k).vanish (isCert w s k.toStable) (serves s w.basic u) x

end Trials

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
