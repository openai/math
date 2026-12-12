module

public import OAI.NumberTheory.Transcendence.Deep.Tray.PLQuot
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Quotient maps on sheaves of pre-log rings

For a vertical map of pre-log rings on sheaves or diagrams, if it's `IsQuot`
at all stalks, we can descend maps that kill the ideal at all stalks; we also
give more flexible constructors that let you specify any descend maps at
the stalks (to achieve convenient definitional equalities).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

namespace PLRingSh.Map

variable {X Y : Site} {P Q : PLRingSh X} {R : PLRingSh Y}

/-- A vertical map is the quotient by ideals on stalks. -/
def IsQuot (f : P.Hom Q) (I : ∀ p, Ideal (P.A p)) : Prop :=
  ∀ p, (f.stalk p).IsQuot (I p)

abbrev IsModN (f : P.Hom Q) (n : ℕ) :=
  IsQuot f (fun p => Ideal.span {(n : P.A p)})


namespace IsQuot

variable {f : P.Hom Q} {I} (h : IsQuot f I)
include h

lemma strict : f.log.IsStrict := fun p => (h p).strict

lemma isLog : Q.log.IsLog := fun p => (h p).isLog

lemma surj (p) : Function.Surjective (f.stalk p).ring := (h p).surj

variable {d : Geom Y X} (hr : R.log.IsLog)
include hr

lemma ext {a b : Q.Map R d} (e : a.pre f = b.pre f) : a = b :=
  ext_stalk fun p => (h (d p)).ext (hr p) (congr_stalk e p)

lemma ext_arrow {a b : Q.Arrow R}
    (e : a.comp f.arrow = b.comp f.arrow) : a = b := by
  rcases a with ⟨d, a⟩
  rcases b with ⟨c, b⟩
  change a.arrow.comp _ = b.arrow.comp _ at e
  rw [← pre_arrow, ← pre_arrow] at e
  have : d = c := congrArg Arrow.base e
  subst c
  cases h.ext hr (arrow_injective e)
  rfl


lemma cancel {a b : Q.Arrow R} :
    a.comp f.arrow = b.comp f.arrow ↔ a = b :=
  ⟨h.ext_arrow hr, fun e => e ▸ rfl⟩

variable (g : P.Map R d)

section

variable (k : ∀ p, (Q.stalk (d p)).Hom (R.stalk p))
  (e : ∀ p, (k p).comp (f.stalk (d p)) = g.stalk p)

/-- Constructor for a lift, given on stalks. -/
def ofStalk : Q.Map R d :=
  let a : RingSh.Map d Q.A R.A := {
    stalk p := (k p).ring
    good := by
      apply (d.pull_map f.vertical_ring).of_surjective (fun p => h.surj (d p))
      intro _ _ hx
      exact (g.ring.good hx).congr (fun p _ => PLRing.Hom.congr_ring (e p).symm _)
  }
  ⟨a, {
    stalk p := (k p).log
    good := h.strict.good hr (b := a) (fun p => (k p).log) (by
      rw [Geom.pull_comp, Geom.pull_id]
      intro _ _ hx
      exact (g.log.good hx).congr (fun p _ => PLRing.Hom.congr_map (e p).symm _))
  }⟩

lemma ofStalk_stalk (p) : (h.ofStalk hr g k e).stalk p = k p := rfl

@[simp] lemma ofStalk_pre : (h.ofStalk hr g k e).pre f = g :=
  ext_stalk e

@[simp] lemma ofStalk_comp : (h.ofStalk hr g k e).arrow.comp f.arrow = g.arrow := by
  rw [← pre_arrow, ofStalk_pre]

end


variable (l : ∀ p, I (d p) ≤ RingHom.ker (g.stalk p).ring)

def lift : Q.Map R d :=
  h.ofStalk hr g (fun p => (h _).lift (hr p) (g.stalk p) (l p))
    (fun _ => PLRing.Hom.IsQuot.lift_comp ..)

lemma lift_stalk (p) :
    (h.lift hr g l).stalk p = (h _).lift (hr p) (g.stalk p) (l p) := rfl

@[simp] lemma lift_pre : (h.lift hr g l).pre f = g :=
  ofStalk_pre ..

@[simp] lemma lift_comp : (h.lift hr g l).arrow.comp f.arrow = g.arrow :=
  ofStalk_comp ..

end IsQuot

namespace IsModN

variable {f : P.Hom Q} {n} (h : f.IsModN n)

include h in
/-- Expose `IsModN` rather than `IsQuot` at stalks. -/
lemma stalk (p) : (f.stalk p).IsModN n :=
  h p

include h in
lemma kill (p) : (n : Q.A p) = 0 :=
  (h.stalk p).kill

abbrev liftN {d : Geom Y X} (hr : R.log.IsLog)
    (g : P.Map R d) (l : ∀ p, (n : R.A p) = 0) : Q.Map R d :=
  h.lift hr g (fun p => (PLRing.Hom.span_nat_le_ker (g.stalk p) n).mpr (l p))

end IsModN

lemma const_isQuot (X : Site) {B C : PLRing} {a : B.Hom C} {I}
    (h : a.IsQuot I) : (const (.id X) a).IsQuot (fun _ => I) :=
  fun _ => h

end PLRingSh.Map


namespace PLRingCoeffs.Map

open CategoryTheory

variable {J : Type*} [Category* J]
variable {S T : Sites J} {P Q : PLRingCoeffs S} {R : PLRingCoeffs T}

def IsQuot (f : P.Hom Q) (I : ∀ i p, Ideal ((P.obj i).A p)) : Prop :=
  ∀ i, (f.app i).IsQuot (I i)

abbrev IsModN (f : P.Hom Q) (n : ℕ) :=
  IsQuot f (fun i p => Ideal.span {(n : (P.obj i).A p)})

namespace IsQuot

variable {f : P.Hom Q} {I} (h : IsQuot f I)
include h

lemma isLog (i) : (Q.obj i).log.IsLog := (h i).isLog

variable {d : T.Map S} (hr : ∀ i, (R.obj i).log.IsLog)
include hr

lemma ext {a b : Map d Q R} (e : a.pre f = b.pre f) : a = b :=
  Map.ext <| funext fun i => (h i).ext (hr i)
    (congrFun (congrArg Map.app e) i)

lemma ext_arrow {a b : Q.Arrow R} (e : a.comp f.arrow = b.comp f.arrow) : a = b :=
  Arrow.ext <| funext fun i => (h i).ext_arrow (hr i)
    (congrFun (congrArg Arrow.app e) i)

lemma cancel {a b : Q.Arrow R} :
    a.comp f.arrow = b.comp f.arrow ↔ a = b :=
  ⟨h.ext_arrow hr, fun e => e ▸ rfl⟩


variable (g : Map d P R)

section
variable (k : ∀ i, (Q.obj i).Map (R.obj i) (d.app i))
  (e : ∀ i, (k i).arrow.comp (f.app i).arrow = (g.app i).arrow)

/-- Constructor for a lift, given on objects. -/
def ofApp : Map d Q R where
  app := k
  naturality {i j} a := by
    apply (h j).ext_arrow (hr i)
    rw [PLRingSh.Arrow.comp_assoc, e, PLRingSh.Arrow.comp_assoc, f.naturality,
      ← PLRingSh.Arrow.comp_assoc, e, g.naturality]

lemma ofApp_app (i) : (h.ofApp hr g k e).app i = k i := rfl

@[simp] lemma ofApp_comp : (h.ofApp hr g k e).arrow.comp f.arrow = g.arrow :=
  Arrow.ext (funext e)

@[simp] lemma ofApp_pre : (h.ofApp hr g k e).pre f = g := by
  rw [← arrow_inj, pre_arrow, ofApp_comp]
end

section
variable (k : ∀ i p, ((Q.obj i).stalk (d.app i p)).Hom ((R.obj i).stalk p))
  (e : ∀ i p, (k i p).comp ((f.app i).stalk (d.app i p)) = (g.app i).stalk p)

/-- Constructor for a lift, given on stalks. -/
def ofStalk : Map d Q R :=
  h.ofApp hr g (fun i => (h i).ofStalk (hr i) (g.app i) (k i) (e i))
    (fun _ => PLRingSh.Map.IsQuot.ofStalk_comp ..)

lemma ofStalk_app (i) :
    (h.ofStalk hr g k e).app i = (h i).ofStalk (hr i) (g.app i) (k i) (e i) := rfl

@[simp] lemma ofStalk_pre : (h.ofStalk hr g k e).pre f = g :=
  ofApp_pre ..

@[simp] lemma ofStalk_comp : (h.ofStalk hr g k e).arrow.comp f.arrow = g.arrow :=
  ofApp_comp ..
end

variable (l : ∀ i p, I i (d.app i p) ≤ RingHom.ker ((g.app i).stalk p).ring)

def lift : Map d Q R :=
  h.ofApp hr g (fun i => (h i).lift (hr i) (g.app i) (l i))
    (fun _ => PLRingSh.Map.IsQuot.lift_comp ..)

lemma lift_app (i) : (h.lift hr g l).app i = (h i).lift (hr i) (g.app i) (l i) := rfl

@[simp] lemma lift_pre : (h.lift hr g l).pre f = g :=
  ofApp_pre ..

@[simp] lemma lift_comp : (h.lift hr g l).arrow.comp f.arrow = g.arrow :=
  ofApp_comp ..

end IsQuot

namespace IsModN

variable {f : P.Hom Q} {n} (h : f.IsModN n)
include h

lemma app (i) : (f.app i).IsModN n := h i

lemma kill (i p) : (n : (Q.obj i).A p) = 0 := (h.app i).kill p

abbrev liftN {d : T.Map S} (hr : ∀ i, (R.obj i).log.IsLog)
    (g : Map d P R) (l : ∀ i p, (n : (R.obj i).A p) = 0) : Map d Q R :=
  h.lift hr g (fun i p => (PLRing.Hom.span_nat_le_ker ((g.app i).stalk p) n).mpr (l i p))

end IsModN

lemma constMap_isQuot (S : Sites J) {B C : PLRing} {a : B.Hom C} {I}
    (h : a.IsQuot I) : (constMap (.id S) a).IsQuot (fun _ _ => I) :=
  fun _ _ => h

end PLRingCoeffs.Map

end OAI.NumberTheory.Transcendence
