module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch

/-!
# Plain-arch rotation

Given a match at r, any model M old, level m no higher than M,
rotate to get `Match.aspect` to plain new at level m. It Holds
if M loose.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open _root_.CategoryTheory AG Space

namespace Match
variable {R : Roster} {S : Shape R} {r : S.Rotor}
  {A : Ordnance S} {B : Ordnance r.dst} {O : Layer S} {m : ℕ}
  (H : r.Match A B) (M : Model O A.T) (le : (m : ℕ∞) ≤ O.level)
  {L : R.Alg}

variable {T : Trait S}

def view (X : Model O T) (le : (m : ℕ∞) ≤ O.level) :
    X.space ⟶ S.atlas m := X.map ≫ O.base ≫ S.forget le

def arrival (r : S.Rotor) (X : Model O T) (le : (m : ℕ∞) ≤ O.level) :
    X.space ⟶ (Layer.plain r.dst m).space :=
  prod.lift X.flexBase (view X le ≫ r.matrix m)

def envoy (r : S.Rotor) (X : Model O T) (le : (m : ℕ∞) ≤ O.level)
    (x : X.space L) (a : S.Actor O.level L) : r.dst.Actor m L :=
  r.actor ((view X le).app x) (Actor.lower le a)

lemma follows (X : Model O T) (le : (m : ℕ∞) ≤ O.level)
    {x y : X.space L} {q : S.inputs L} {a : S.Actor O.level L}
    (ha : a.Fits q) {g : Allowed (X.flexBase.app x) q}
    (e : X.map.app y = O.lift q a (X.map.app x) ha g) :
    X.flexBase.app y = X.flexBase.app x ∧
    (view X le).app y = (ha.lower le).act ((view X le).app x) := by
  constructor
  · change O.t.app (X.map.app y) = _
    erw [e,O.t_lift]; rfl
  · change (S.forget le).app (O.base.app (X.map.app y)) = _
    erw [e,O.base_lift, ha.forget_act]; rfl

lemma follows_arrow (X : Model O T) (le : (m : ℕ∞) ≤ O.level)
    (a : X.gd.arr L) :
    X.flexBase.app (X.gd.tgt.app a) = X.flexBase.app a.src ∧
    (view X le).app (X.gd.tgt.app a) =
      (a.fits.lower le).act ((view X le).app a.src) := by
  apply follows X le a.fits
    (g := (X.input_eq a.src).symm ▸ T.allowed (X.flexBase.app a.src))
  exact (X.equivariant.act ..).trans (O.lift_congr (X.input_eq _).symm rfl rfl)

lemma goes (r : S.Rotor) (X : Model O T) (le : (m : ℕ∞) ≤ O.level)
    {x y : X.space L} {q : S.inputs L} {a : S.Actor O.level L}
    (ha : a.Fits q)
    (e : X.flexBase.app y = X.flexBase.app x ∧
      (view X le).app y = (ha.lower le).act ((view X le).app x))
    {d} (eq : r.input.app q = d)
    (h : (envoy r X le x a).Fits d) {g} :
    (Layer.plain r.dst m).lift d (envoy r X le x a) ((arrival r X le).app x) h g =
      (arrival r X le).app y := by
  subst d
  refine Prod.ext e.1.symm ?_
  symm
  change (r.matrix m).app ((view X le).app y) = _
  rw [e.2,r.matrix_act]
  rfl

lemma map_envoy (r : S.Rotor) (X : Model O T) (le : (m : ℕ∞) ≤ O.level)
    (x : X.space L) (a : S.Actor O.level L) {C : R.Alg} (f : L ⟶ C) :
    envoy r X le (X.space.map f x) (Actor.map f a) = Actor.map f (envoy r X le x a) := by
  rw [envoy, (view X le).naturality, Actor.lower_map,r.actor_map]; rfl

include H in
lemma here (x : M.space L) :
    r.input.app (M.input.app x) =
    B.T.input.app ((Layer.plain r.dst m).t.app ((arrival r M le).app x)) := by
  erw [M.input_eq,H.input]; rfl

def trip :
    GD.Map M.gd ((Layer.plain r.dst m).reframe B.T).gd (arrival r M le) where
  arr := {
    app a := ⟨(arrival r M le).app a.src, envoy r M le a.src a.actor, by
      change Actor.Fits _ (B.T.input.app ((Layer.plain r.dst m).t.app
        ((arrival r M le).app a.src)))
      rw [← H.here]
      exact r.fits_actor (a.fits.lower le) _⟩
    naturality _ _ := Reframe.Arrow.ext ((arrival r M le).naturality ..) (map_envoy ..)
  }
  src _ := rfl
  tgt a := by
    apply goes _ _ _ a.fits (follows_arrow ..) (H.here ..)
    exact B.T.allowed _
  comp a b e := by
    refine Reframe.Arrow.ext rfl ?_
    change envoy r M le a.src (b.actor * a.actor) =
      envoy r M le b.src b.actor * envoy r M le a.src a.actor
    change M.gd.tgt.app a = b.src at e
    rw [← e]
    unfold envoy
    rw [map_mul,r.actor_mul (a.fits.lower le),(follows_arrow M le a).2]

def aspect : Arch M (.plain r.dst m) B.T (𝟙 _) where
  tgt := arrival r M le
  base _ := rfl
  map := (M.gd.restrictMap _).trans (H.trip M le)
  cover := .id _

lemma aspect_tgt (x : M.space L) :
    (H.aspect M le).tgt.app x = (arrival r M le).app x := rfl

lemma aspect_actor (a : (M.gd.restrict (𝟙 _)).arr L) :
    ((H.aspect M le).map.arr.app a).actor = envoy r M le a.left a.val.actor := by
  change envoy r M le a.val.src a.val.actor = _
  congr 1
  exact a.edge.src

open Filter

lemma aspect_tests (n k : ℕ) (big : n + 1 ≤ k) (s : M.Slack A.N k) :
    (H.aspect M le).Tests s B.N n := by
  intro L C _ _ _ x y _ f _ _ e a h lift
  obtain ⟨v,q⟩ := H.nudge (M.flexBase.app x) n k big e
  refine ⟨v,envoy r M le x a, ?fit, ?_, ?_⟩
  case fit =>
    change Actor.Fits _ (B.T.nudge B.N n (M.flexBase.app x) v)
    rw [← q]
    exact r.fits_actor (h.lower le) _
  · apply goes r M le h (follows M le h (g := A.T.allowed_nudge _ _ _ _) _) q
    change s.lift x e a h = y at lift
    rw [← lift]
    exact s.over ..
  · intro b eb _ ea
    rw [aspect_actor,eb,ea,map_envoy]
    rfl

lemma aspect_holds (loose : M.Loose A.N) : (H.aspect M le).Holds A.N B.N := by
  intro n
  filter_upwards [eventually_atTop.mpr loose.eventually, eventually_ge_atTop (n+1)]
  rintro k ⟨s⟩ big
  exact ⟨s,H.aspect_tests M le n k big s⟩

end Match

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
