module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Restarts
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool

/-!
# PM at one marker

A zigzag as in `Spindle`, but retaining marker, common mass,
width inequalities at every generating step and regularity at
all its vertices. We only need this at fixed marker. For our
use it's OK to drop Hardiness.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Cuisine Sponge Sack Filter

variable {I : Type} {M : Machine I}

inductive Jaws (s : Station I) (p : Lamps M) (x : Qty) (m : I → Marker) (c : ℝ) :
    Batch M.N → Batch M.N → Prop where
  | bite {X X' u u'} (f : Tape M X X') :
      Swell M s x X u m c → Swell M s x X' u' m c →
      (∀ᶠ i in s.U.f, u i ≤ u' i) → f.Neutral s p →
      Jaws s p x m c X X'
  | symm {X Y} : Jaws s p x m c X Y → Jaws s p x m c Y X
  | trans {X Y Z} : Jaws s p x m c X Y → Jaws s p x m c Y Z → Jaws s p x m c X Z

variable {s : Station I} {p : Lamps M} {x : Qty} {m : I → Marker} {c : ℝ}
    {a b : Sack M} (k : Iris.Final s m)

include k

private lemma flex (X : Batch M.N) (u : I → Qty) :
    (uniform X u m).FitsMono s (fun _ => ∅) m where
  fit := fit_empty ..
  mono := uniform_mono
  ok := (k.valid.and k.gate).mono fun i h => ⟨h.1.1.1,h.2,(s.K i).empty_before _⟩
  allowed := ⟨k.valid.mono fun _ => And.right,k.valid.mono fun _ h => h.1.2.2⟩
  spare := k.roleSpare

private lemma swings (hx : s.F.White x) (ha : a.Valid s x c)
    (e : a.Mono s m ∧ a.Serene s) :
    Swell M s x a.box a.year m c := by
  have t := ha.converges.congr' e.1.mass
  refine ⟨⟨⟨ha.approaches,ha.allowed,?_⟩,⟨ha.spare,e.2⟩,?_,bounded_above t⟩, hx, t⟩
  · exact ha.term.mono fun _ v j => ⟨(v j).1,(v j).2.1⟩
  · filter_upwards [ha.term, e.1, k.valid, k.gate] with i v l h g
    exact ⟨fun j => l j ▸ (v j).2.2.1,h.1,g⟩

private lemma snaps (hp : Aboard s p) (hx : s.F.White x) {r}
    (t : Haul.Pull s x c (fun _ => ∅) r (fun a => a.Mono s m ∧ a.Serene s) a b) :
    Jaws s p x m c a.box b.box := by
  induction t with
  | step _ f ha e hb d _ fee arc _ =>
    refine .bite f (swings k hx ha e) (swings k hx hb d) fee ?_
    exact (arc.floats hp hx (ha.sailed hp.pad).near (hb.sailed hp.pad).near).neutral
      (fun i => (hp.full i).toGood)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

variable {X X' : Batch M.N} {u u' : I → Qty}

-- Haul law specialization; cf. Sponge.spindle_of_law
lemma jaws [Haul.Ready] (hp : Aboard s p)
    (h : Swell M s x X u m c)
    (h' : Swell M s x X' u' m c) :
    Jaws s p x m c X X' := by
  have z : s.Open (fun _ => ∅) :=
    ⟨k.roleSpare.mono (.of_forall fun _ => Finset.empty_subset _),
      .of_forall fun _ _ v => (Finset.notMem_empty _ v).elim⟩
  have bank : BankZone (M := M) s.U (fun _ => ⊤) :=
    Eventually.of_forall fun i => (M.bench i).S.bank_top
  have e := (Haul.Ready.law hp _ .empty z _ bank _ _ (valid_uniform h) (valid_uniform h')
    _ _ (flex k ..) (flex k ..)).1 rfl
  exact snaps k hp h.white (e.mono fun _ v => ⟨v.1,v.2 (high_of_swell h)
    h.marked.regular.regular h'.marked.regular.regular⟩)

omit k in
lemma Jaws.restart (e : Jaws s p x m c X X') {t} (r : Restarts s t) :
    Jaws t p x m c X X' := by
  induction e with
  | bite f h h' fee n =>
    refine .bite f (r.swell h) (r.swell h') ?_ ?_
    · rw [← r]; exact fee
    · rw [← r]; exact n
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

def Reloaded (s : Station I) (p : Lamps M) : Prop :=
  ∃ t, Restarts s t ∧ Aboard t p

lemma Reloaded.path [Haul.Ready] (hp : Reloaded s p)
    (h : Swell M s x X u m c)
    (h' : Swell M s x X' u' m c) :
    Jaws s p x m c X X' := by
  obtain ⟨t,r,p⟩ := hp
  have l : Iris.Final t m := by
    rw [← r]
    exact ⟨k.toFinalMarker,k.gate⟩
  exact (jaws l p (r.swell h) (r.swell h')).restart r.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
