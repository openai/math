module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Initial
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Sound
public import OAI.NumberTheory.Langlands.Hyper.Rooms.Transitions

/-!
# Line transitions and Chern classes (P3 §25)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms FundamentalCurve Hyper

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  (U : Setup D P) [U.Good] (b : Bool)

/-- Either both rings and extensions unreduced or both reduced. -/
abbrev side : Extension D P where
  T := U.ext.T
  D := U.ds
  present := match b with
    | false => U.ext.present
    | true => U.red.present

variable {U b} {X Y : D.Test} {x : (U.N X)ˣ} {p : P} {d : VAt U.ds X}

lemma Stamp.side [HaveOmega k] (h : U.Stamp b X p x d) :
    (U.side b).Lifted 0 p d := by
  cases b <;> exact h.label

/-- Line in frames, by transitions j/i on a locally inhabited presheaf.
`Bracket 0` means regular unit. -/
structure Scroll (U : Setup D P) [U.Good] (b : Bool) where
  cover : Rooms D.J
  edge (I) : cover.chamber I → cover.chamber I → (U.N I)ˣ
  reg (I i j) : U.Bracket b I 0 (edge I i j)
  res {I J} (u : I ⟶ J) (i j) :
    U.npu u (edge J i j) = edge I (cover.res u i) (cover.res u j)
  tri (I i j l) : edge I i l = edge I i j * edge I j l

variable [HaveOmega k]

def Bracket.dlog (h : U.Bracket b X 0 x) : VAt (U.side b).A X :=
  ⟨h.choose, (U.side b).mem_asub.mpr h.choose_spec.side⟩

lemma Bracket.stamp_dlog (h : U.Bracket b X 0 x) :
    U.Stamp b X 0 x h.dlog.val := h.choose_spec

variable [IsSite D] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma Bracket.res_dlog {y : (U.N Y)ˣ} (u : Y ⟶ X) (h : U.Bracket b X 0 x)
    (j : U.Bracket b Y 0 y) (e : U.npu u x = y) :
    resm _ u h.dlog = j.dlog := by
  subst y
  exact Subtype.ext ((h.stamp_dlog.pull u).unique j.stamp_dlog)


lemma Bracket.add_dlog {y z} (h : U.Bracket b X 0 x)
    (i : U.Bracket b X 0 y) (j : U.Bracket b X 0 z) (e : x = y * z) :
    h.dlog = i.dlog + j.dlog := by
  subst x
  exact Subtype.ext (h.stamp_dlog.unique (i.stamp_dlog.mul j.stamp_dlog))

namespace Scroll

variable (s : U.Scroll b)

def transitions : s.cover.Transition (asSys (U.side b).A) where
  step X i j := (s.reg X i j).dlog
  res u i j := Bracket.res_dlog u _ _ (s.res u i j)
  add X i j l := Bracket.add_dlog _ _ _ (s.tri X i j l)

def chern : H1 D.J (U.side b).A := s.transitions.classOne

/-- Change of frames on a common refinement. -/
lemma chern_congr (t : U.Scroll b) (r : Rooms D.J)
    (a : r.Map s.cover) (c : r.Map t.cover)
    (v : ∀ I, r.chamber I → (U.N I)ˣ)
    (res : ∀ {I J} (u : I ⟶ J) j, U.npu u (v J j) = v I (r.res u j))
    (reg : ∀ I j, U.Bracket b I 0 (v I j))
    (change : ∀ I i j,
      s.edge I (a.send I i) (a.send I j) * v I i =
      t.edge I (c.send I i) (c.send I j) * v I j) :
    s.chern = t.chern := by
  let s' := s.transitions.on a
  let t' := t.transitions.on c
  change s.transitions.classOne = t.transitions.classOne
  rw [← s'.classOne_refine a s.transitions (fun _ _ _ => rfl),
      ← t'.classOne_refine c t.transitions (fun _ _ _ => rfl)]
  refine s'.classOne_congr t' (fun I j => (reg I j).dlog)
    (fun u j => Bracket.res_dlog u _ _ (res u j)) (fun I i j => ?_)
  rw [← add_sub_assoc, eq_sub_iff_add_eq]
  apply Subtype.ext
  have h := (s.reg I (a.send I i) (a.send I j)).stamp_dlog.mul (reg I i).stamp_dlog
  rw [change] at h
  exact h.unique ((t.reg I _ _).stamp_dlog.mul (reg I j).stamp_dlog)

/-- Tensoring lines in frames. -/
def prod (t : U.Scroll b) : U.Scroll b where
  cover := s.cover.prod t.cover
  edge I i j := s.edge I i.1 j.1 * t.edge I i.2 j.2
  reg I i j := by simpa only [add_zero] using (s.reg I i.1 j.1).mul (t.reg I i.2 j.2)
  res u i j := by rw [map_mul,s.res,t.res]; rfl
  tri I i j l := by rw [s.tri I i.1 j.1,t.tri I i.2 j.2]; ac_rfl

lemma chern_prod (t : U.Scroll b) : (s.prod t).chern = s.chern + t.chern := by
  let a : (s.prod t).cover.Map s.cover := s.cover.fst t.cover
  let c : (s.prod t).cover.Map t.cover := s.cover.snd t.cover
  let s' := s.transitions.on a
  let t' := t.transitions.on c
  change (s.prod t).transitions.classOne = s.transitions.classOne + t.transitions.classOne
  rw [← s'.classOne_refine a s.transitions (fun _ _ _ => rfl),
      ← t'.classOne_refine c t.transitions (fun _ _ _ => rfl)]
  refine (s.prod t).transitions.classOne_add s' t' fun I i j => ?_
  exact Bracket.add_dlog ((s.prod t).reg I i j) (s.reg I _ _) (t.reg I _ _) rfl

end Scroll

namespace Written

variable (w : U.Written) (b) (p : P)

/-- The frames as a (locally inhabited) family. -/
def rooms : Rooms D.J where
  chamber X := ULift {x // U.Frame b X p x}
  res u i := .up ⟨_,i.down.property.pull u⟩
  id _ _ := ULift.ext _ _ (Subtype.ext (Units.ext (np_id ..)))
  comp _ _ _ := ULift.ext _ _ (Subtype.ext (npu_comp ..).symm)
  cover _ := ⟨⊤,D.J.top_mem _,fun {Y} _ _ =>
    let ⟨x,h⟩ := w.exists_bracket (b := b) (p := -p) (X := Y)
    ⟨.up ⟨x,h⟩⟩⟩

/-- Cartier line: transition j/i for inverse-equation frames i, j. -/
def scroll : U.Scroll b where
  cover := w.rooms b p
  edge _ i j := j.down.val * i.down.val⁻¹
  reg _ i j := (add_neg_cancel (-p)) ▸ j.down.property.mul i.down.property.inv
  res u i j := by rw [map_mul,map_inv]; rfl
  tri _ i j l := by
    rw [mul_comm (j.down.val * _)]
    group

private def note (i : (w.rooms b p).chamber X) : VAt U.ds X := i.down.property.choose

omit [HaveOmega k] [IsSite D] in
private lemma marked (i : (w.rooms b p).chamber X) :
    U.Stamp b X (-p) i.down.val (w.note b p i) := i.down.property.choose_spec

/-- Chern class of the Cartier line via dlog equals connecting class of `(0,-p)`. -/
theorem scroll_chern (s : Γₘ (U.side b).B)
    (h : ∀ X, (s.app X).val = (0,-p)) :
    (w.scroll b p).chern = (U.side b).seq.boundary s := by
  let e := (U.side b).seq
  let lift (X) (i : (w.scroll b p).cover.chamber X) : VAt (U.side b).C X :=
    ⟨((0,-p),w.note b p i),(U.side b).mem_csub.mpr (w.marked b p i).side⟩
  refine (w.scroll b p).transitions.classOne_boundary e.extn (asGlobal s) lift
    (fun {X Y} f i => Subtype.ext (Prod.ext (Prod.ext (map_zero (resm (U.side b).T f)) rfl) ?_))
    (fun X _ => ?_) (fun X i j => ?_)
  · exact ((w.marked b p i).pull f).unique (w.marked b p ((w.rooms b p).res f i))
  · rw [asGlobal_app,ULift.down_up,one_smul]
    exact Subtype.ext (h X).symm
  · refine Subtype.ext (Prod.ext (sub_self _).symm ?_)
    exact ((w.scroll b p).reg X i j).stamp_dlog.unique
      (sub_eq_add_neg (w.note b p j) (w.note b p i) ▸
        (w.marked b p j).mul (w.marked b p i).inv)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

/-- Unreduced cycle class. -/
lemma scroll_unreduced (r : l.Ready X) :
    (w.scroll false p).chern = r.boundary (0,-p) :=
  w.scroll_chern false p (r.enter (0,-p)) (fun Y => by
    rw [r.enter_val]; change ((l.tensor 0).app Y,-p) = _
    rw [map_zero]; rfl)

/-- Reduced cycle class for use in the chiral ring. -/
lemma scroll_reduced (g : l.trial.Good D.J) (a : l.trial.Abundant D.J) :
    (w.scroll true p).chern = g.boundary (0,-p) := by
  have hh : ∀ s, U.red.Has (l.label s) := Extension.trial_has a
  refine Eq.trans ?_ (Extension.trial_boundary hh (0,-p)).symm
  exact w.scroll_chern true p (U.red.validSections ⟨_,hh (0,-p)⟩) (fun Y => by
    change ((l.tensor 0).app Y,-p) = _
    rw [map_zero]; rfl)

end Written
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
