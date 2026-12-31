module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Manuscript

/-!
# The dlog comparison at the level of the frame torsor

Paper 3 cart:equations. `c₁` via push of frame torsor by dlog; identification
with the lift torsor over the negative profile. Relative trivialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable [Points k]

/-- A lift of (0,p), taking the reduced extension if b=true.
At p=0 this is the coefficient object A (resp. A_*).
-/
def Label (b : Bool) {X : D.Test} (p : P) (d : VAt U.ds X) : Prop :=
  match b with
  | false => U.ext.Lifted 0 p d
  | true => U.red.Lifted 0 p d

/-- Frames for p are inverse brackets for p, equivalently brackets for -p.
At p=0 frames are exactly regular units. -/
abbrev Frame (b : Bool) (X : D.Test) (p : P) :=
  U.Bracket b X (-p)

/-- Graph of dlog. -/
abbrev Dlog (b : Bool) (X : D.Test) := U.Stamp b X 0

variable {U} {b : Bool} {X : D.Test} {x y : (U.N X)ˣ} {p q : P} {d e : VAt U.ds X}

omit [U.Good] in
lemma Label.add (h : U.Label b p d) (j : U.Label b q e) : U.Label b (p+q) (d+e) := by
  cases b <;> simpa only [add_zero] using! Extension.Lifted.add h j

omit [U.Good] in
lemma Label.neg (h : U.Label b p d) : U.Label b (-p) (-d) := by
  cases b <;> simpa only [neg_zero] using! Extension.Lifted.neg h

variable [HaveOmega k]


lemma Stamp.label (h : U.Stamp b X p x d) : U.Label b p d := by
  cases b
  · exact h.lifted
  · exact h.reduced rfl

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

/-- The map from frame × coefficient to lift fiber, (x,a)↦d+a for d the
unique stamp at x, realizes the whole fiber. -/
lemma Written.fiber (w : U.Written) :
    U.Label b (-p) e ↔
      ∃ x a d, U.Stamp b X (-p) x d ∧ U.Label b 0 a ∧ d + a = e := by
  constructor
  · intro j
    obtain ⟨x,d,h⟩ := w.exists_bracket (p:=-p) (X:=X) (b:=b)
    exact ⟨x,-d+e,d,h,by simpa using h.label.neg.add j,add_neg_cancel_left ..⟩
  · rintro ⟨_,_,_,h,j,rfl⟩
    simpa using h.label.add j

omit [HaveOmega k] in
/-- Equality of images is exactly the relation that defines push of torsors
along dlog, with transition y/x. -/
lemma push_iff [IsSite D] (h : U.Stamp b X (-p) x d) (j : U.Stamp b X (-p) y e)
    (a a' : VAt U.ds X) :
    d + a = e + a' ↔ U.Dlog b X (y*x⁻¹) (a-a') := by
  have t : U.Dlog b X (y*x⁻¹) (e-d) := by
    simpa only [add_neg_cancel, ← sub_eq_add_neg] using j.mul h.inv
  rw [add_comm d, ← sub_eq_sub_iff_add_eq_add]
  exact ⟨fun g => g.symm ▸ t, fun g => g.unique t⟩


omit [HaveOmega k] in
/-- Unreduced frame 1 and coordinate 0 on the support complement. -/
lemma stamp_off (h : (U.ord.patch (U.ord.support p)).on X = ⊤) :
    U.Stamp false X (-p) 1 0 := by
  have g : U.Seal X p 1 0 :=
    ⟨_,1,.one h le_rfl,map_one _,watermark_one⟩
  simpa using ((g.stamp (b:=false) (by simp)).inv)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
