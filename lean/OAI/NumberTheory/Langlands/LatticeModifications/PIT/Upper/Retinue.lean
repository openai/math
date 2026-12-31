module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
The array convoy. Selectors see one-hop switches; therefore authorization
and legality hold for the whole convoy. Candidate verification completed
in `Retinue.Gangway`.
-/

open Program
open scoped Ac

namespace Retinue

variable (x : Word e) (p : e.Packet)

abbrev Idx (i) := (p.val.box i).idx.el
abbrev atom (i) (k) := (p.val.box i).term k
abbrev payment := x.tag + p.val.tag
abbrev text (i k) := x.text i ∪ word (atom p i k)

structure Note (M : Machine I) (i : I) where
  txt : Tokens
  pitch : M.Mask i → EntryCoin M i txt

instance (i : I) : Nonempty (Note M i) := ⟨∅,0⟩

@[instance_reducible]
def Note.hop {i} (n : Note M i) := pulseHop _ n.pitch

abbrev Song := ∀ i k, M.Mask i → EntryCoin M i (text x p i k)

variable {x p} (a : Song x p)

@[instance_reducible]
def note (i) (k : Idx p i) : Note M i := ⟨_,a i k⟩

def Concert :=
  ∀ n : (i : I) → Note M i, (∀ᶠ i in e.st.U.f, n i ∈ Set.range (note a i)) →
    e.Switch (payment x p) (Y := fun i => (n i).txt) (fun i => (n i).pitch)

lemma exists_concert {x : Word e} {p : e.Packet}
    (h : e.SwitchArray (payment x p) x.text p.val.box) :
    ∃ a : Song x p, Concert a := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun n s => h _ _ ?_⟩
  filter_upwards [s] with i w
  dsimp only
  generalize n i = v at *
  obtain ⟨j,rfl⟩ := w
  exact ⟨j,rfl,rfl⟩

@[instance_reducible]
def convoy : Convoy M D 1 where
  fee := payment x p
  base := ⟨fun i => ⟨(p.val.box i).idx,fun k => ⟨0,(atom p i k).aux⟩⟩,0⟩
  hop i k := (note a i k).hop

lemma motion (h : Concert a) (m) (s : (convoy a).Selects e.st.U m) :
    e.motion (payment x p) m := by
  have w : ∀ᶠ i in e.st.U.f, ∃ n ∈ Set.range (note a i), n.hop = m i :=
    s.mono fun _ ⟨j,w⟩ => ⟨_,⟨j,rfl⟩,w⟩
  obtain ⟨n,t⟩ := e.st.U.eventually_exists.mp w
  exact (h n (t.mono fun _ => And.left)).pulses _ (t.mono fun _ k => k.2.symm)

variable {G : Guard M} {v w : Vtx 1}

def guarded (G : Guard M) := ∀ n : (i : I) → Note M i, (∀ᶠ i in e.st.U.f, n i ∈ Set.range (note a i)) →
      G.OK e.st.U (Pulse.shot (Y := fun i => (n i).txt) (fun i => (n i).pitch))

lemma uniform (g : G.Good e.st.U) (h : guarded a G)
    (d : v ≤ w) :
    ∀ᶠ i in e.st.U.f, ∀ n ∈ Set.range (note a i), ∀ j,
      G.accepts i (n.hop.walk j d) := by
  rcases vlt d with rfl|⟨rfl,rfl⟩
  · filter_upwards [g] with i c n _ j
    rw [show n.hop.walk j d = _ from (soundHop _ n.pitch).id ..]
    exact (c.id _).ofEq _

  · rw [e.st.U.eventually_forall]
    intro n
    by_cases k : ∀ᶠ i in e.st.U.f, n i ∈ Set.range (note a i)
    · exact (h n k).mono fun i t _ j => t j () ()
    · exact (Ultrafilter.eventually_not.mpr k).mono fun i z m => (z m).elim

lemma guarded_convoy (g : G.Good e.st.U) (h : guarded a G) (d : v ≤ w) :
    G.OK e.st.U ((convoy a).board.map d) := by
  filter_upwards [g,uniform a g h d] with i c s j k l
  rcases eq_or_ne k l with rfl|z
  · rw [convoy_at]
    exact Guard.accepts_regrade (c.whisk (s _ ⟨k,rfl⟩ j) _) _
  · have w' : (((convoy a).board.map d).val i j).at k l = 0 := by
      exact Mat.rows_ne _ _ z
    rw [w']
    exact c.zero ..

lemma legal (b : e.Basic) (h : Concert a) (d : v ≤ w) :
    e.loom.Legal ((convoy a).board.map d) :=
  ⟨guarded_convoy a (Guard.good_ofRegion _) (fun n k => (h n k).legal.1) d,
   guarded_convoy a b.good (fun n k => (h n k).legal.2) d⟩

end Retinue

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
