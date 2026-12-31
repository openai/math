module

import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Double
public import OAI.NumberTheory.Langlands.ED.StrictGauge

/-!
# Splitting off one part of a family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open CategoryTheory.Langlands

open ED bip ArithmeticIntersections Arith
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]

abbrev EndD (D : Diagram d R.B) := ∀ W, Mor (R.gen (D W)) (R.gen (D W))

def Slides {D : Diagram d R.B} (p : EndD D) : Prop :=
  ∀ {W V} (a : Division.Arrow W V),
    R.gen.map (D.map a) ≫ₐ p V = p W ≫ₐ R.gen.map (D.map a)

variable {D : Diagram d R.B}

/-- A part on which the family is `A`. -/
structure Part (p : EndD D) (A : Diagram d R.B) where
  send W : Mor (R.gen (D W)) (R.gen (A W))
  natural : ∀ {W V} (a : Division.Arrow W V),
    R.gen.map (D.map a) ≫ₐ send V = send W ≫ₐ R.gen.map (A.map a)
  rat W : Bundle.Rat (D W) (A W) (send W)
  range W : ∃ g, send W ≫ₐ g = p W ∧ g ≫ₐ send W = aid _

abbrev pad (D : Diagram d R.B) (Z : R.Bundle) := D.post (tRight Z.inB)

def epad (p : EndD D) (Z : R.Bundle) : EndD (pad D Z) := fun W => p W ▷ₐ Z.gen

lemma Slides.epadded {p : EndD D} (h : Slides p) (Z : R.Bundle) : Slides (epad p Z) := by
  intro W V a
  dsimp only [epad,pad,Diagram.post,tRight]
  rw [gen_map_tMap,← tMap_seq,← tMap_seq,h]; erw [Mor.aid_seq,Mor.seq_aid]

@[no_expose] def Part.padded {p : EndD D} {A} (d : Part p A) (Z : R.Bundle) :
    Part (epad p Z) (pad A Z) where
  send W := d.send W ▷ₐ Z.gen
  natural := by
    intro W V a
    dsimp only [pad,Diagram.post,tRight]
    rw [gen_map_tMap,gen_map_tMap,← tMap_seq,← tMap_seq,d.natural]; erw [Mor.aid_seq,Mor.seq_aid]
  rat W := (d.rat W).tensor Z.rat_aid
  range W := by
    obtain ⟨g,i,j⟩ := d.range W
    refine ⟨g ▷ₐ Z.gen,?_,?_⟩
    · erw [← tMap_seq,i,Mor.aid_seq]; rfl
    · erw [← tMap_seq,j,Mor.aid_seq,tMap_aid]; rfl

def other (p : EndD D) : EndD D := fun W => aid _ - p W

lemma epad_other (p : EndD D) (Z : R.Bundle) : epad (other p) Z = other (epad p Z) := by
  funext W
  dsimp only [epad,other]
  erw [sub_tMap,tMap_aid]; rfl

section

variable {C : Ac} {X Y Z : C} {p : Mor X X}

/-- Reading one projector's output. -/
def Outlet (p : Mor X X) (f : Mor X Y) : Prop :=
  ∃ g, f ≫ₐ g = p ∧ g ≫ₐ f = aid _

omit [Division] in
lemma Outlet.fix {f : Mor X Y} (i : Outlet p f) : p ≫ₐ f = f := by
  obtain ⟨g,rfl,t⟩ := i
  rw [Mor.seq_assoc,t,Mor.seq_aid]

omit [Division] in
lemma Outlet.stop {f : Mor X Y} (i : Outlet p f) : (aid _ - p) ≫ₐ f = 0 := by
  rw [Mor.sub_seq,Mor.aid_seq,i.fix,sub_self]

omit [Division] in
lemma Outlet.lift {f : Mor X Y} {g : Mor X Z}
    (i : Outlet p f) (j : Outlet (aid _ - p) g) :
    (lift f g).IsIso := by
  have k := i.stop
  have l : p ≫ₐ g = 0 := by simpa using j.stop
  obtain ⟨a,r,s⟩ := i
  obtain ⟨b,t,u⟩ := j
  have x : a ≫ₐ g = 0 := by
    simpa [← r, ← Mor.seq_assoc,s] using congrArg (a ≫ₐ ·) l
  have y : b ≫ₐ f = 0 := by
    simpa [← t, ← Mor.seq_assoc,u] using congrArg (b ≫ₐ ·) k
  refine ⟨desc a b, ?_, ?_⟩
  · rw [lift_desc,r,t,add_sub_cancel]
  · apply ext_in <;> apply ext_out <;> simp [s,u,x,y]

end

section
variable {X : R.Bundle} {Y Z : R.B}

def quilt (f : Mor X.gen (R.gen Y)) (g : Mor X.gen (R.gen Z)) : Mor X.gen (R.gen (bip Y Z)) :=
  lift f g ≫ₐ (R.gen.bipIso Y Z).inv

omit [Division] in
lemma quilt_iso {p f g} (h : Outlet p f) (k : Outlet (aid _ - p) g) :
    (quilt (X := X) (Y := Y) (Z := Z) f g).IsIso :=
  (h.lift k).seq (R.gen.bipIso _ _).inv_isIso

omit [Division] in
lemma quilt_rat {f g} (h : X.Rat Y f) (k : X.Rat Z g) :
    X.Rat (bip Y Z) (quilt f g) := by
  unfold quilt
  change X.Rat _ (lift f g ≫ₐ desc (R.gen.map inl) (R.gen.map inr))
  rw [lift_desc]
  exact (h.seq (Bundle.rat_map ..)).add (k.seq (Bundle.rat_map ..))

omit [Division] in
lemma quilt_nat {Y' Z' : R.B} {a : Mor Y Y'} {b : Mor Z Z'} {r : Mor X.gen X.gen}
    {f : Mor X.gen (R.gen Y)} {g : Mor X.gen (R.gen Z)}
    {f' : Mor X.gen (R.gen Y')} {g' : Mor X.gen (R.gen Z')}
    (h : f ≫ₐ R.gen.map a = r ≫ₐ f') (k : g ≫ₐ R.gen.map b = r ≫ₐ g') :
    quilt f g ≫ₐ R.gen.map (bip.map a b) = r ≫ₐ quilt f' g' := by
  apply (R.gen.bipIso Y' Z').hom_isIso.cancel_right.mp
  simp only [quilt,Mor.seq_assoc,R.gen.bipIso_natural,IsoA.inv_hom_seq,
    IsoA.inv_hom,Mor.seq_aid]
  apply ext_in <;> simp [h,k]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
