module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

variable {T : DGCat.{0}} [Stable T] {I : Type} (P : I → Price T.triCat)
  {m : Seal.Mode}

/-- Whether the recipe calls for an attachment (at a boundary with given evaluation). -/
def Wants : (t : Tile I m) → Diag t.start T → Prop
  | .mark, x => IsIso x.arr
  | .cut .., _ => True
  | .up _, x => ∃ i, (P i).SeqSummit x
  | .down _, x => ∃ i, (P i).TwrSummit x

omit [Stable T] in
private lemma tip (G : Graph) (b i : Bool) (R : Diag arrow (G.shape ⤇ T) → Prop)
    (Q : Diag G.shape T → Prop)
    (req : ∀ x, R x → Tip.Const G (x.ob b) ∧ Q (x.ob i))
    (sol : ∀ x, Q x → ∃ y, R y ∧ y.ob i = x)
    (x : Diag G.shape T) :
    (∃ y, ((Tip.along G b i).pull T).obj y = x ∧ R ((Tip.read G b T).obj y)) ↔ Q x := by
  constructor
  · rintro ⟨y,rfl,h⟩
    rw [Tip.side_read]
    exact (req _ h).2
  · intro h
    obtain ⟨y,d,e⟩ := sol x h
    obtain ⟨z,rfl⟩ := Tip.realize G b y (req _ d).1
    exact ⟨z,(Tip.side_read G b i z).trans e,d⟩

/-- A request exists exactly at such evaluations of the boundary. -/
theorem requests_iff (c : ∀ i, m.Complete (P i)) (t : Tile I m) (x : Diag t.start T) :
    (∃ y, (t.incl.pull T).obj y = x ∧ Allow P t y) ↔ Wants P t x := by
  cases t with
  | mark =>
    constructor
    · rintro ⟨y,rfl,_⟩
      exact (Invert.holds _).mp (Invert.marks.holds y)
    · intro h
      have k : Invert.marks.Holds x := (Invert.holds x).mpr h
      exact ⟨_,Invert.marks.pull_promote x k,trivial⟩
  | cut i a =>
    obtain ⟨y,d,e⟩ := has_cut (P i) a (x.ob Shape.one.v)
    exact ⟨fun _ => trivial,fun _ => ⟨y,Shape.one.ext e,d⟩⟩
  | up b =>
    refine tip seqGraph true false (fun y => ∃ i, Up (P i) y)
      (fun z => ∃ i, (P i).SeqSummit z) ?_ ?_ x
    · rintro _ ⟨i,d⟩
      exact ⟨(const_seq _).mpr d.2.isConst,i,d.1⟩
    · rintro _ ⟨i,h⟩
      obtain ⟨y,d,e⟩ := has_up ((c i).direct b) h
      exact ⟨y,⟨i,d⟩,e⟩
  | down b =>
    refine tip twrGraph false true (fun y => ∃ i, Down (P i) y)
      (fun z => ∃ i, (P i).TwrSummit z) ?_ ?_ x
    · rintro _ ⟨i,d⟩
      exact ⟨(const_twr _).mpr d.2.isConst,i,d.1⟩
    · rintro _ ⟨i,h⟩
      obtain ⟨y,d,e⟩ := has_down ((c i).inverse b) h
      exact ⟨y,⟨i,d⟩,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
