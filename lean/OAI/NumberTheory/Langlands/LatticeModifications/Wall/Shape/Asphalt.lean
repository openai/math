module

public import OAI.NumberTheory.Langlands.LatticeModifications.VAlignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flight

/-!
# Road surface laws

Base-change formulæ and low-level key uniqueness.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape
open Profile

variable {R : Roster} {S : Shape R} {A B : R.Alg} {m l : ℕ∞}

lemma bridge_jet (h : S.Fits m l) (x : S.FullMat A) :
    (S.bridge h).app (jet l x) =
      (S.trim m).map (core.proj ..) (S.track m x) :=
  congrArg ((S.trim m).map (core.proj ..))
    (track_eq h.spare (S.of_carrier h.right_pos (jet l x)))

lemma forgetJet (hl : m ≤ l) (x : S.FullMat A) :
    (S.forget hl).app (jet l x) = jet m x :=
  congrArg (fun z => Matrices.map z x) (show (JetRing.lower hl).comp JetRing.of =
    JetRing.of from RingHom.ext (JetRing.lower_of hl))

lemma jet_surj (h : 0 < l) (z : S.atlas l A) : ∃ x : S.FullMat A, jet l x = z :=
  ⟨_,S.of_carrier h z⟩

lemma cross_bridge {m' l' : ℕ∞} (h : S.Fits m l) (h' : S.Fits m' l')
    (hm : m ≤ m') (hl : l ≤ l') :
    S.bridge h' ≫ S.lowerTrim hm = S.forget hl ≫ S.bridge h := by
  refine Space.hom_ext fun _ z => ?_
  obtain ⟨x,rfl⟩ := jet_surj h'.right_pos z
  rw [Space.comp_app,Space.comp_app,forgetJet,bridge_jet,bridge_jet,
    Hom.naturality, lowerTrim_track]

lemma bridge_eq [PerfectRing A R.p] (h : S.Fits m l) (x y : S.FullMat A) :
    (S.bridge h).app (jet l x) = (S.bridge h).app (jet l y) ↔
      S.track m x = S.track m y := by
  rw [bridge_jet,bridge_jet]
  constructor
  · intro e
    have d := congrArg ((S.trim m).map (inv (core.proj R.p A))) e
    simpa only [← Space.map_comp, IsIso.hom_inv_id, Space.map_id] using d
  · exact congrArg _

/-- Full team of actors over the core. -/
abbrev Race (S : Shape R) (A : R.Alg) := S.Team (R.Coord A)

abbrev Pilot (R : Roster) (A : R.Alg) := Guides R (R.Coord A)

namespace Race

def strip : S.Race A →* S.Changes (WittVector R.p (R.Coord A)) where
  toFun a i := (fun j => ((a i).edge j).val,(a i).close)
  map_one' := rfl
  map_mul' _ _ := rfl

def token (l : ℕ∞) : S.Race A →* S.Actor l A :=
  (Changes.map JetRing.of).comp strip

lemma fits (l) (a : S.Race A) : (token l a).Fits 0 := by
  have e : (strip a).Fit (fun _ => (R.p : WittVector R.p (R.Coord A))) := fun i j => ((a i).edge j).property
  exact e.map _ (fun _ => by change _ = R.tag l 0; simp [Ground.tag])

lemma lower_token (a : S.Race A) (h : m ≤ l) :
    Actor.lower h (token l a) = token m a :=
  congrArg (fun f => Changes.map f (strip a)) (show (JetRing.lower h).comp JetRing.of =
    JetRing.of from RingHom.ext (JetRing.lower_of h))

def pilot (a : S.Race A) : Pilot R A := fun i => (a i).close

def drive (a : S.Race A) (x : S.FullMat A) : S.FullMat A :=
  fun i => Actors.act (twistW R A) (a i) (x i)

def map (f : A ⟶ B) (a : S.Race A) : S.Race B :=
  fun i => Baton.map (core.map R.p f).hom.toRingHom (a i)

lemma map_token (f : A ⟶ B) (l) (a : S.Race A) :
    Actor.map f (token l a) = token l (map f a) :=
  congrArg (fun g => Changes.map g (strip a)) (show (R.jetMap l f).comp JetRing.of =
    JetRing.of.comp (wmap f) from RingHom.ext (fun _ => JetRing.map_of ..))

end Race

def Pilot.map (f : A ⟶ B) (g : Pilot R A) : Pilot R B :=
  fun i => Gauge.map (wmap f) (g i)

/-- Witness for Key: alignment with a guiding closing gauge. -/
abbrev Voucher (m : ℕ∞) (x y : S.FullMat A) (g : Pilot R A) (a : S.Race A) :=
  Aligns m x y (fun i => twistW R A (g i)) g a

namespace Voucher
open Race
open Gauge (trunc)

variable {x y z : S.FullMat A} {g h : Pilot R A} {a b : S.Race A}

lemma drive (m) (x : S.FullMat A) (a : S.Race A) : Voucher m x (a.drive x) a.pilot a :=
  ⟨fun _ => Baton.sends_act ..,fun _ => rfl⟩

lemma act (s : Voucher m x y g a) :
    (fits m a).act (jet m x) = jet m y := by
  suffices ∀ pf : Changes.Fit (S.tags m 0) (token m a),
      Changes.Fit.act (twist R m A) pf (jet m x) = jet m y from this _
  rw [show S.tags m (A:=A) 0 = fun _ => (R.p : R.Jet m A) from funext fun _ =>
    show R.tag m 0 = _ by simp [Ground.tag]]
  intro pf
  funext i
  exact ((s.sends i).mono le_top).act (twist R m A) (by rw [map_twistW_jet,s.final])

lemma mul (s : Voucher m y z g a) (t : Voucher m x y h b) :
    Voucher m x z (g*h) (a*b) where
  sends i := by rw [Pi.mul_apply _ _ i, map_mul]; exact (s.sends i).mul (t.sends i)
  final i := by
    change trunc m ((a i).close * (b i).close) = trunc m (g i * h i)
    rw [map_mul,map_mul,s.final,t.final]

lemma map (s : Voucher m x y g a) (f : A ⟶ B) :
    Voucher m (Matrices.map (wmap f) x) (Matrices.map (wmap f) y)
      (Pilot.map f g) (Race.map f a) where
  sends i := by
    rw [Pilot.map, ← map_twistW]
    exact (s.sends i).map_exact _
  final i := by
    change trunc m (Gauge.map (wmap f) (a i).close) = trunc m (Gauge.map (wmap f) (g i))
    rw [Gauge.trunc_map,Gauge.trunc_map,s.final]

lemma unique {x' y' : S.FullMat A}
    (s : Voucher m x y g a) (t : Voucher m x' y' h b)
    (hl : S.throttle m ≤ l)
    (hx : jet l x = jet l x') (hy : jet l y = jet l y')
    (e : ∀ i, trunc (S.throttle m) (g i) = trunc (S.throttle m) (h i)) :
    token m a = token m b := by
  funext i
  have v := ((s.sends i).mono le_top).congr (congrFun hx i) (congrFun hy i)
  have he : trunc (S.throttle m) (twistW R A (g i)) =
      trunc (S.throttle m) (twistW R A (h i)) := by
    rw [map_twistW_jet,map_twistW_jet,e]
  have u := (v.mono hl).unique ((t.sends i).mono le_top) (S.loss_le m i) he
  exact congrArg (fun r => (fun j => (Actors.edge r j).val, r.close)) u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Voucher
