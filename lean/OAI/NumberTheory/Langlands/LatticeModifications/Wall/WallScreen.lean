module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# Screens

A finite observation on the marked wall. For the semantic condition
we use arbitrary perfect rings and inspectors: full atlas points
with choices of marks over basic loci. This avoids having to fix
families of marking charts as part of the parameters.

At an inspector the observation is determined by a label, in a locally
constant way (we use Stone labels). It is unchanged by remarking and
changing the label compatibly. It is required that all geometric
points at finite level actually come from observations.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape

variable {R : Roster}

/-! ## Inspectors

A formulation of having a mark on each slot over its basic locus,
independently of construction of that closed locus. We ask for a mark
there in the following sense. On any perfect-ring test where the slot
admits a mark, we have one naturally in such tests. (Not a priori
with a uniform bound on denominators.)

This is useful in indexing observations without a dependence on
choices of marking neighborhoods.
-/

/-- Full atlas point with marking choices. -/
structure Inspector (S : Shape R) (A : R.Alg) where
  x : S.atlas ⊤ A
  marker {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) (i : R.I)
    (h : S.Markable ((S.atlas ⊤).map f x) i) : R.RatGauge B
  mark {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) i h :
    S.Mark ((S.atlas ⊤).map f x) i (marker f i h)
  natural {B C : R.Alg} [PerfectRing B R.p] [PerfectRing C R.p]
    (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (e : f ≫ g = k) i h h' :
    R.ratMap g (marker f i h) = marker k i h'

namespace Inspector

variable {S : Shape R} {A B C : R.Alg}


@[ext]
lemma ext {x y : Inspector S A} (e : x.x = y.x) (m :
    ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) i h h',
    x.marker f i h = y.marker f i h') : x = y := by
  cases x; cases y; cases e; congr
  funext B _ f i h; exact m f i _ _

/-- Using full marks at the atlas point itself. -/
def ofMark {x : S.atlas ⊤ A} (g : R.I → R.RatGauge A) (h : ∀ i, S.Mark x i (g i)) :
    Inspector S A where
  x := x
  marker f i _ := R.ratMap f (g i)
  mark f i _ := (h i).map f
  natural _ _ _ e _ _ _ := by rw [← e, Ground.ratMap_comp]

def map (f : A ⟶ B) (x : Inspector S A) : Inspector S B where
  x := (S.atlas ⊤).map f x.x
  marker g i h := x.marker (f ≫ g) i (by rwa [Space.map_comp])
  mark g i h := by
    simpa only [Space.map_comp] using x.mark (f ≫ g) i (by rwa [Space.map_comp])
  natural _ _ _ e _ _ _ := x.natural _ _ _ (by rw [Category.assoc,e]) _ _ _

@[simp] lemma map_x (f : A ⟶ B) (x : Inspector S A) :
    (x.map f).x = (S.atlas ⊤).map f x.x := rfl

lemma marker_congr [PerfectRing B R.p] (x : Inspector S A) {f g : A ⟶ B} (e : f = g)
    {i : R.I} {h k} : x.marker f i h = x.marker g i k := by cases e; rfl


@[simp] lemma map_id (x : Inspector S A) : x.map (𝟙 A) = x :=
  ext ((S.atlas ⊤).map_id _) (fun _ _ _ _ => x.marker_congr (Category.id_comp _))

lemma map_comp (x : Inspector S A) (f : A ⟶ B) (g : B ⟶ C) :
    x.map (f ≫ g) = (x.map f).map g :=
  ext ((S.atlas ⊤).map_comp ..) (fun _ _ _ _ => x.marker_congr (Category.assoc ..))

end Inspector

namespace Shape.Actor.Fits

variable {S : Shape R} {A B : R.Alg} {a : S.Actor ⊤ A} (ha : a.Fits 0)

include ha

lemma map_zero (f : A ⟶ B) : (Actor.map f a).Fits 0 := by
  simpa [S.map_input_zero] using ha.map f

lemma map_act_zero (x : S.atlas ⊤ A) (f : A ⟶ B) :
    (S.atlas ⊤).map f (ha.act x) = (ha.map_zero f).act ((S.atlas ⊤).map f x) :=
  (ha.map_act _ _).trans (act_congr _ (S.map_input_zero f))

def actInspector (x : Inspector S A) : Inspector S A where
  x := ha.act x.x
  marker f i h :=
    x.marker f i (by rwa [ha.map_act_zero, markable_act] at h) *
      (close i (Actor.map f a))⁻¹
  mark f i h := by rw [ha.map_act_zero]; exact (x.mark ..).act _
  natural f g _ e _ _ _ := by
    rw [_root_.map_mul, map_inv, map_close, ← Actor.map_comp, e]
    exact congrArg (· * _) (x.natural f g _ e _ _ _)

end Shape.Actor.Fits
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

namespace Ground

variable (G : Ground)

def ratConst (A : G.Alg) : G.J →* G.RatGauge A :=
  (G.ratMap (fromBase A)).comp
    J.gauge

lemma ratConst_F (A : G.Alg) (j) : G.ratF A (G.ratConst A j) = G.ratConst A j := by
  rw [ratConst, MonoidHom.comp_apply, ← G.ratMap_F]
  exact congrArg (G.ratMap (fromBase A)) j.property

lemma ratMap_ratConst {A B : G.Alg} (f : A ⟶ B) (j) :
    G.ratMap f (G.ratConst A j) = G.ratConst B j := by
  simp only [ratConst, MonoidHom.comp_apply, ← Ground.ratMap_comp, fromBase_comp]

end Ground

variable {R : Roster} {S : Shape R} {A B : R.Alg}

lemma Shape.Mark.shift {x : S.atlas ⊤ A} {i g} (h : S.Mark x i g) (j : R.J) :
    S.Mark x i (R.ratConst A j * g) := by
  rw [Mark, map_mul, Ground.ratConst_F, mul_assoc]
  exact congrArg _ h

namespace Inspector

def shift (j : R.JAll) (x : Inspector S A) : Inspector S A where
  x := x.x
  marker {B} _ f i h := R.ratConst B (j i) * x.marker f i h
  mark _ _ _ := (x.mark ..).shift _
  natural f g _ e _ _ _ := by
    rw [map_mul, Ground.ratMap_ratConst]
    exact congrArg _ (x.natural f g _ e _ _ _)

instance : MulAction R.JAll (Inspector S A) where
  smul := shift
  one_smul x := ext rfl (by
    intro _ _ f i _ _
    change R.ratConst _ 1 * _ = _
    rw [map_one, one_mul])
  mul_smul _ _ _ := ext rfl (by
    intro _ _ f i _ _
    change R.ratConst _ (_ * _) * _ = _
    rw [map_mul, mul_assoc]; rfl)

@[simp] lemma smul_x (j : R.JAll) (x : Inspector S A) : (j • x).x = x.x := rfl

lemma map_smul (j : R.JAll) (x : Inspector S A) (f : A ⟶ B) :
    (j • x).map f = j • x.map f := rfl

end Inspector
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape MulOpposite

variable {R : Roster}

abbrev Setting.Stone (D : Setting R) := D.plaques.Stone

/-- Semantics of a screen on a layer. -/
structure Reading {S : Shape R} (D : Setting R) (O : Layer S) where
  pick {A : R.Alg} [PerfectRing A R.p] : Inspector S A → D.Stone → O.sp A
  base {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d :
    O.spBase.app (pick x d) = (S.forget le_top).app x.x
  map {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]
    (f : A ⟶ B) (x : Inspector S A) d :
    O.sp.map f (pick x d) = pick (x.map f) d

  reframe {A : R.Alg} [PerfectRing A R.p]
    (x : Inspector S A) d (a : S.Actor ⊤ A) (ha : a.Fits 0) :
    O.spAct.act (Actor.lower le_top a) (pick x d) (ha.lower _) =
      pick (ha.actInspector x) d
  shift {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) d (j : R.JAll) :
    pick (j • x) d = pick x (op j • d)
  lc {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) (y : O.sp A) :
    IsOpen {d | pick x d = y}
  surj {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
    [PerfectRing (CommAlgCat.of R.k K) R.p]
    (x : Inspector S (CommAlgCat.of R.k K)) (y : O.sp (CommAlgCat.of R.k K))
    (e : O.spBase.app y = (S.forget le_top).app x.x) :
    ∃ d, pick x d = y

structure Screen (D : Setting R) (S : Shape R) extends Layer S where
  reading : Reading D toLayer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

