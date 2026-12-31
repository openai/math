module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Positioning the projector in each summand
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Matrix FieldSetup FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (a : S.QuakeShape)

def slideNum (s : Bool) : ∀ i : S.clock.Panel, Fin (a.pairs s (S.clock.reads i))
  | .inl i => (a.arr s).legEquiv.symm i
  | .inr _ => (0 : Fin 1)

def slide (s : Bool) (i : S.clock.Panel) : a.Horizon s (S.clock.reads i) :=
  .inl (slideNum a s i, true)

lemma panel_slide (s i) :
    a.panel s _ (slideNum a s i) = i := by
  cases i
  · exact congrArg Sum.inl ((a.arr s).legEquiv.apply_symm_apply _)
  · rfl

variable {p : Nat.Primes} {a}

lemma slide_hit {s i} {J : Pin} {t j v k} (ht : Ordered p a s t)
    (hs : Slot S J t i j) (ha : J.Active p v k) :
    (a.slab p s t (slide a s i)).Hit p k (v + j) := by
  simp only [Slab.Hit,slide,QuakeShape.slab,QuakeShape.round,
    Round.slab,Round.ofPairs_left,Round.ofPairs_mid,
    QuakeShape.jumpHi,QuakeShape.jumpLo,panel_slide]

  rw [panel_slide, add_right_comm]
  constructor
  · exact sub_lt_iff_lt_add.mp (Real.exp_lt_exp.mp (hs.lo ▸ ha.1))
  · refine le_trans (le_sub_iff_add_le.mp (Real.exp_le_exp.mp (ha.2.trans hs.hi))) ?_
    cases i with
    | inl i => exact (ht.1.basic.mono (.inl i) (show (2 : Fin 5) < 3 by decide)).le
    | inr i => exact le_rfl

variable (a) (r : S.Reading)

abbrev Format (i) :=
  Projector (S.Idx (S.clock.reads i))
    ((a.profile (r i)).size (a.spot r i)) ((a.profile (r i)).Factors (a.spot r i))
    (S.spec (S.clock.reads i)).Lane

def sockets : ∀ i : S.clock.Panel, Shelf (S.Idx (S.clock.reads i))
    ((a.profile (r i)).size (a.spot r i)) ((a.profile (r i)).Factors (a.spot r i))
    (S.spec (S.clock.reads i)).Lane
  | .inl _ => S.shelf
  | .inr _ => Shelf.one _

def highway : ∀ i : S.clock.Panel, (S.spec (S.clock.reads i)).Lane
  | .inl i => (a.mark r (.inl i)).down
  | .inr _ => ()

def glasses (i) : Format a r i :=
  ⟨sockets a r i, a.mark r i, highway a r i⟩

lemma rank (i) : (glasses a r i).s.rank = 1 := by
  cases i with
  | inl i =>
    change ((a.arr _).profile.word.get _).rank = _
    rw [Arrangement.word_get, Arrangement.rank_one]
  | inr => rfl

@[instance_reducible] def laneDec (b) : DecidableEq (S.spec b).Lane :=
  BankSpec.instDecidableEqLaneSummand S.n S.Emb S.aux.dim b

attribute [local instance] laneDec

lemma frames {l : S.Scope p} {q : l.Quake} (x : q.Pair) (i) :
    let X := (x.site (r i)).plate
    ∃ g h : q.shape.InkFrame r i (FrameC p),
      Coset.mk (AinfC p) g = x.prev r i ∧ Coset.mk (AinfC p) h = x.post r i ∧
      (S.rack _).fill (X.frame (slide q.shape (r i) i)) =
        (glasses q.shape r i).showBoth g h := by
  intro X
  have hx : q.Presents X (x.string (r i)) := q.presents_plate ..
  cases i with
  | inr i =>
    refine ⟨1, fun _ => X.aux i, ?_, hx.aux i, ?_⟩
    · rfl
    · rfl
  | inl i =>
    let j := (q.shape.arr (r (.inl i))).legEquiv.symm i
    let d := ((q.shape.profile (r (.inl i))).word.get j).down
    let g := X.vertex j.castSucc
    let h := X.vertex j.succ
    refine ⟨g,h, hx.vertex _, hx.vertex _, ?_⟩
    change S.shelf.fill (S.loadRows
      (X.vertex (if d then (j.castSucc,j.succ) else (j.succ,j.castSucc)).1,
        X.vertex (if d then (j.castSucc,j.succ) else (j.succ,j.castSucc)).2)) =
      S.shelf.fill (fun b => if b = d then camera d h else camera (!d) g)
    congr 1; funext b
    cases b <;> cases d <;> rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
