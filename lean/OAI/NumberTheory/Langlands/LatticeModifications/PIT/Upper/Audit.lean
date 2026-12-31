module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Receipt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
A course under audit: a reading permission on a rising route meets
each declaration.
-/

open Program cpx

structure Audit (c : Course e) (h : Heading D ι) (t : Stamp M) (r : Reader M D) : Prop
    extends c.Route h t, Permit e h t r where
  clears {n} {X : Board M D n} (g : e.program.Runs X) :
    c.declares X → toPermit.Clears g.cube

variable {c : Course e} {h : Heading D ι} {t : Stamp M} {r : Reader M D}

lemma audited_full (b : e.Basic) (k : e.Rise) (v : r.Verified e) (s : t.Normal e.st) :
    Audit (Course.full e) e.head t r where
  toPermit := permit_signed b v t
  toRoute := full_route b k s
  clears {n X} g T := by
    change e.program.Tile X at T
    induction T with
    | root _ d =>
      exact (Permit.clears_iff _ g).mpr (fun x _ => v.primitive _ x g d)
    | wl j k _ ih => exact (ih j).wl j k g

section
variable (b : e.Basic) {l : Launch M D} (k : l.Local e)

lemma launch_dom (x : Moor e t) (v) :
    x.dom h ((candidate b k).runs.cube.obj v) ↔
      x.dom h ((launch_runs b k).cube.obj v) := by
  change (x.fits (l.convoy.board.obj v).box.use ∧
    h.Live (x.sheet.tag + (l.convoy.board.obj v).tag)) ↔ _
  rw [tag_convoy,use_convoy]
  rfl


omit [AddCommGroup D] in
lemma fits_hull {x : Context M D} {J : Type*} [Finite J] {f : J → Addr I}
    (a : ∀ j, x.Use e.st (f j)) :
    ∃ A, x.Use e.st A ∧ ∀ j i, f j i ⊆ A i := by
  suffices ∀ S : Set J, S.Finite → ∃ A, x.Use e.st A ∧ ∀ j ∈ S, ∀ i, f j i ⊆ A i by
    obtain ⟨A,w,g⟩ := this _ Set.finite_univ
    exact ⟨A,w,fun j => g j (Set.mem_univ j)⟩
  intro S fin
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨_,x.use_empty, fun _ h => h.elim⟩
  | @insert j S _ _ ih =>
    obtain ⟨A,w,g⟩ := ih
    refine ⟨_,w.union (a j),?_⟩
    rintro j (rfl|m) i
    · exact Finset.subset_union_right
    · exact (g j m i).trans Finset.subset_union_left

lemma fits_all {x : Context M D} (a : ∀ v, x.Use e.st (l.board.obj v).box.use) :
    x.Use e.st l.all := by
  obtain ⟨A,w,g⟩ := fits_hull (e := e) a
  refine w.mono (.of_forall fun i j z => ?_)
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp z
  specialize g v i
  rw [use_launch] at g
  exact g h

lemma clears_pivot (w : Permit e h t r) (p : Voyage.Pivot e h t r l) :
    w.Clears (candidate b k).runs.cube := by

  refine Permit.Clears.iso ?_ (iso_convoy b k).symm fun x v => (launch_dom b k x v).mp
  exact (w.clears_iff _).mpr fun x s g a => p x s g (fits_all (e := e) a)

end

namespace Audit

variable (a : Audit c h t r)

@[instance_reducible]
def page (x : Moor e t) : c.test.Reading r.heart.C where
  dom := x.dom h
  eval := a.toPermit.eval x
  add := inferInstanceAs (a.toPermit.eval x).Additive

lemma page_basic (x) : (a.page x).Basic := by
  rintro _ ⟨n,X,g,d,rfl⟩ w
  rw [Test.Reading.apply_tot]
  exact a.clears g d x w

lemma launch {l : Launch M D} (k : l.Local e) (g : c.invites l) :
    a.toPermit.Clears (launch_runs a.basic k).cube :=
  (a.clears _ g).iso (iso_convoy a.basic k)
    fun x v => (launch_dom a.basic k x v).mpr

end Audit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
