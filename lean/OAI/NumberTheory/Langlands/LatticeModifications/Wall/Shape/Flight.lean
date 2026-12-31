module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment.Wing

/-! Orbit calibration chart. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Increment

variable {R : Roster} (S : Shape R) (l : ℕ)

/-- Parameter zone. -/
def loft : Space R.k where
  obj A := {v : R.meadow (S.Wing l) A // Good (pad v)}
  map f v :=
    ⟨(R.meadow _).map f v.1, v.2.map_pad (core.map R.p f).hom.toRingHom⟩
  map_id v := Subtype.ext ((R.meadow _).map_id v.1)
  map_comp f g v := Subtype.ext ((R.meadow _).map_comp f g v.1)

def loftIncl : S.loft l ⟶ R.meadow (S.Wing l) :=
  ⟨Subtype.val,fun _ _ => rfl⟩

abbrev FullMat (A : R.Alg) := S.Matrices (WittVector R.p (R.Coord A))

variable {S l} {A B : R.Alg}

def jet (m : ℕ∞) (x : S.FullMat A) : S.atlas m A := Matrices.map JetRing.of x

def loft.zero : S.loft l A := ⟨fun _ => 0,by
  show Good (pad (0 : S.Wing l → _))
  rw [pad_zero]; exact good_zero⟩

abbrev wmap (f : A ⟶ B) :=
  WittVector.map (p := R.p) (core.map R.p f).hom.toRingHom

lemma map_jet (f : A ⟶ B) (x : S.FullMat A) (m : ℕ∞) :
    (S.atlas m).map f (jet m x) = jet m (Matrices.map (wmap f) x) := by
  exact congrArg (fun g => Matrices.map g x) (show (R.jetMap m f).comp JetRing.of =
    JetRing.of.comp (wmap f) from RingHom.ext fun _ => JetRing.map_of ..)

def twistW (R : Roster) (A : R.Alg) :
    Gauge R.n R.E (WittVector R.p (R.Coord A)) →* Gauge R.n R.E (WittVector R.p (R.Coord A)) :=
  Gauge.shiftMap R.σ (WittVector.map (pfrob _ R.p))

lemma map_twistW (f : A ⟶ B) (g) :
    Gauge.map (wmap f) (twistW R _ g) = twistW R _ (Gauge.map (wmap f) g) := by
  refine congrArg (fun z => Gauge.shiftMap R.σ z g) (show
    (wmap f).comp (WittVector.map (pfrob _ R.p)) =
    (WittVector.map (pfrob _ R.p)).comp (wmap f) from ?_)
  ext w i
  simp only [wmap, RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff]
  exact map_pow _ _ _

def launch (x : S.FullMat (baseAlg R.k)) (A : R.Alg) : S.FullMat A :=
  Matrices.map (wmap (fromBase A)) x

lemma launch_base (x : S.FullMat (baseAlg R.k)) : launch x _ = x := by
  rw [launch,wmap,fromBase_baseAlg,core.map_id]
  change Matrices.map (WittVector.map (.id _)) x = x
  simp

lemma map_launch (x : S.FullMat (baseAlg R.k)) (f : A ⟶ B) :
    Matrices.map (wmap f) (launch x A) = launch x B := by
  refine congrArg (fun g => Matrices.map g x) (show (wmap f).comp (wmap (fromBase A)) =
    wmap (fromBase B) from ?_)
  rw [← fromBase_comp f]
  simp only [wmap,core.map_comp]
  ext w i; simp


variable (k : ℕ) [NeZero k] (l) [NeZero l]

def flight (x : S.FullMat (baseAlg R.k)) (m : ℕ∞) : S.loft l ⟶ S.atlas m where
  app := fun v => jet m (fly k (twistW R _) (launch x _) v.2)
  naturality f v := by
    erw [map_jet,fly_map _ _ _ (twistW R _) (map_twistW f),map_launch]; rfl

lemma flight_zero (x : S.FullMat (baseAlg R.k)) (m : ℕ∞) :
    (flight l k x m).app loft.zero = jet m x := by
  change jet _ (fly _ _ _ (v := (0 : S.Wing l → _)) _) = _
  erw [fly_zero, launch_base]

lemma forget_flight (x : S.FullMat (baseAlg R.k)) {m n : ℕ∞} (h : n ≤ m) :
    flight l k x m ≫ S.forget h = flight l k x n := by
  ext A v
  exact congrArg (fun f => Matrices.map f (fly k (twistW R _) (launch x A) v.2))
    (show (JetRing.lower h).comp JetRing.of = JetRing.of from
      RingHom.ext fun _ => JetRing.lower_of (h := h) _)


variable {l}

def oar (v : S.loft l A) : S.Changes (WittVector R.p (R.Coord A)) :=
  fun i =>
    let h := (crew v.2 i)⁻¹
    (fun j => (h.edge j).val, h.close)

lemma oar_fit (v : S.loft l A) : (oar v).Fit (fun _ => (R.p : WittVector R.p (R.Coord A))) :=
  fun i j => (((crew v.2 i)⁻¹).edge j).property

def wingActor (m : ℕ∞) (v : S.loft l A) : S.Actor m A :=
  Changes.map JetRing.of (oar v)

private lemma tag_zero (j : S.Panel) (m : ℕ∞) :
    JetRing.of R.p = S.tags m (fun _ => (0 : R.Coord A)) j := by
  simp [tags,Ground.tag]

lemma wing_fits (m : ℕ∞) (v : S.loft l A) :
    (wingActor m v).Fits (fun _ => 0) :=
  (oar_fit v).map _ (fun _ => tag_zero ..)

lemma map_twistW_jet (m : ℕ∞) (g) :
    Gauge.map JetRing.of (twistW R A g) = twist R m A (Gauge.map JetRing.of g) :=
  congrArg (fun f => Gauge.shiftMap R.σ f g) (show
    JetRing.of.comp (WittVector.map (pfrob _ R.p)) = (R.twist m A).comp JetRing.of from
      RingHom.ext fun _ => (JetRing.map_of ..).symm)

lemma flight_act (x : S.FullMat (baseAlg R.k)) (m : ℕ∞) (v : S.loft l A) :
    (flight l l x m).app v = (wing_fits m v).act (jet m (launch x A)) := by
  change jet _ _ = _
  refine Eq.trans ?_ (Changes.Fit.map_act _ (oar_fit v) (launch x A) _ (fun _ => tag_zero ..) _ (map_twistW_jet m))
  exact congrArg (jet m) (funext fun i => fly_act ..)


private lemma map_inv_eq {G H : Type} [Group G] [Group H] {p : G →* H} {a : G} {b : H}
    (h : p a = b) : p (a⁻¹) = b⁻¹ := by rw [map_inv,h]

private lemma map_oar (v : S.loft l A) (f : A ⟶ B) :
    Changes.map (wmap f) (oar v) = oar ((S.loft l).map f v) := by
  funext i
  have eq := map_crew (core.map R.p f).hom.toRingHom v.2 i
  let strip (u : (S.profile i).Actors (fun _ => (R.p : WittVector R.p (R.Coord B)))) :=
    (fun j => (u.edge j).val, u.close)
  exact congrArg strip (map_inv_eq eq)

lemma map_wingActor (m : ℕ∞) (v : S.loft l A) (f : A ⟶ B) :
    Actor.map f (wingActor m v) = wingActor m ((S.loft l).map f v) := by
  simp only [wingActor, ← map_oar, Actor.map, ← Changes.map_comp]
  refine congrArg (fun g => Changes.map g _) (RingHom.ext ?_)

  exact fun _ => JetRing.map_of ..

lemma wingActor_zero (m : ℕ∞) :
    wingActor m (loft.zero : S.loft l A) = 1 := by
  have ho : oar (loft.zero : S.loft l A) = 1 := by
    funext i
    have h : crew (loft.zero : S.loft l A).2 i = 1 := by
      apply outgoing_injective
      erw [outgoing_crew,map_one]
      exact congrFun ((roll_congr pad_zero (loft.zero : S.loft l A).2 good_zero).trans roll_zero) i
    unfold oar
    rw [h, inv_one]
    rfl
  rw [wingActor,ho,map_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
