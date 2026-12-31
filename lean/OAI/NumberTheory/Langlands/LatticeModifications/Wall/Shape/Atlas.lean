module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Core

/-! # Space of vertex matrices, and frame changes -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG

variable {R : Roster} (S : Shape R) (l : ℕ∞)

/-- Matrix atlas. -/
def atlas : Space R.k where
  obj A := S.Matrices (R.Jet l A)
  map f := Matrices.map (R.jetMap l f)
  map_id _ := by rw [Ground.jetMap_id]; rfl
  map_comp _ _ _ := by rw [Ground.jetMap_comp]; rfl

def twist (R : Roster) (l : ℕ∞) (A : R.Alg) :
    Gauge R.n R.E (R.Jet l A) →* Gauge R.n R.E (R.Jet l A) :=
  Gauge.shiftMap R.σ (R.twist l A)

lemma twist_intertwine (R : Roster) {l m : ℕ∞} {A B : R.Alg}
    (f : R.Jet l A →+* R.Jet m B) (h : f.comp (R.twist l A) = (R.twist m B).comp f) (g) :
    Gauge.map f (twist R l A g) = twist R m B (Gauge.map f g) :=
  congrArg (fun z => Gauge.shiftMap R.σ z g) h

/-- Changes of frame at level `l`, not yet imposing edge compatibility. -/
abbrev Actor (A : R.Alg) := S.Changes (R.Jet l A)

variable {S l} {A B C : R.Alg}

namespace Actor

def map (f : A ⟶ B) : S.Actor l A →* S.Actor l B :=
  Changes.map (R.jetMap l f)


@[simp] lemma map_id (a : S.Actor l A) : map (𝟙 A) a = a := by
  rw [map, Ground.jetMap_id]; rfl

lemma map_comp (a : S.Actor l A) (f : A ⟶ B) (g : B ⟶ C) :
    map (f ≫ g) a = map g (map f a) := by
  rw [map, Ground.jetMap_comp]; rfl

def Fits (a : S.Actor l A) (q : S.inputs A) : Prop :=
  Changes.Fit (S.tags l q) a

lemma fits_one (q : S.inputs A) : Fits (1 : S.Actor l A) q := Changes.fit_one _

namespace Fits

variable {a b : S.Actor l A} {q : S.inputs A}

lemma mul (ha : a.Fits q) (hb : b.Fits q) : (a*b).Fits q :=
  Changes.Fit.mul ha hb

lemma inv (ha : a.Fits q) : (a⁻¹).Fits q := Changes.Fit.inv ha

lemma map (ha : a.Fits q) (f : A ⟶ B) : (Actor.map f a).Fits (S.inputs.map f q) :=
  Changes.Fit.map ha _ (fun _ => R.map_tag l f _)

def act (ha : a.Fits q) (x : S.atlas l A) : S.atlas l A :=
  Changes.Fit.act (twist ..) ha x

lemma act_one (q : S.inputs A) (x : S.atlas l A) :
    (fits_one q).act x = x :=
  Changes.Fit.act_one ..

lemma act_mul (ha : a.Fits q) (hb : b.Fits q) (x : S.atlas l A) :
    (ha.mul hb).act x = ha.act (hb.act x) :=
  Changes.Fit.act_mul _ ha hb x


lemma map_act (ha : a.Fits q) (x : S.atlas l A) (f : A ⟶ B) :
    (S.atlas l).map f (ha.act x) = (ha.map f).act ((S.atlas l).map f x) :=
  Changes.Fit.map_act _ ha x _ (fun _ => R.map_tag l f _) _
    (twist_intertwine _ _ (R.map_twist l f))

lemma act_congr (x : S.atlas l A) {q' : S.inputs A}
    {ha : a.Fits q} {ha' : a.Fits q'} (e : q = q') :
    ha.act x = ha'.act x := by cases e; rfl

end Fits
end Actor

variable {m n : ℕ∞}

/-- Lowering the level. -/
def forget (S : Shape R) (h : m ≤ l) : S.atlas l ⟶ S.atlas m where
  app := Matrices.map (JetRing.lower h)
  naturality f x := congrArg (fun z => Matrices.map z x) (R.lower_map f h)

@[simp] lemma forget_refl (x : S.atlas l A) : (S.forget le_rfl).app x = x := by
  change Matrices.map (JetRing.lower le_rfl) x = x
  rw [show JetRing.lower le_rfl = .id (R.Jet l A) from RingHom.ext JetRing.lower_refl]
  rfl

lemma forget_forget (x : S.atlas l A) (h : m ≤ l) (k : n ≤ m) :
    (S.forget k).app ((S.forget h).app x) = (S.forget (k.trans h)).app x :=
  congrArg (fun z => Matrices.map z x) (show (JetRing.lower k).comp (JetRing.lower h) =
    JetRing.lower (k.trans h) from RingHom.ext (JetRing.lower_lower k h))


namespace Actor

def lower (h : m ≤ l) : S.Actor l A →* S.Actor m A := Changes.map (JetRing.lower h)

@[simp] lemma lower_refl (a : S.Actor l A) : lower le_rfl a = a := by
  rw [lower, show JetRing.lower le_rfl = .id (R.Jet l A) from RingHom.ext JetRing.lower_refl]
  rfl

lemma lower_lower (a : S.Actor l A) (h : m ≤ l) (k : n ≤ m) :
    lower k (lower h a) = lower (k.trans h) a :=
  congrArg (fun z => Changes.map z a) (show (JetRing.lower k).comp (JetRing.lower h) =
    JetRing.lower (k.trans h) from RingHom.ext (JetRing.lower_lower k h))

lemma lower_map (a : S.Actor l A) (h : m ≤ l) (f : A ⟶ B) :
    lower h (map f a) = map f (lower h a) :=
  congrArg (fun z => Changes.map z a) (R.lower_map f h)

variable {a : S.Actor l A} {q : S.inputs A}

lemma Fits.lower (ha : a.Fits q) (h : m ≤ l) : (lower h a).Fits q :=
  Changes.Fit.map ha _ (fun _ => R.lower_tag h _)

lemma Fits.forget_act (ha : a.Fits q) (h : m ≤ l) (x) :
    (S.forget h).app (ha.act x) = (ha.lower h).act ((S.forget h).app x) :=
  Changes.Fit.map_act _ ha x _ (fun _ => R.lower_tag h _) _
    (twist_intertwine _ _ (R.lower_twist h))

end Actor
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
