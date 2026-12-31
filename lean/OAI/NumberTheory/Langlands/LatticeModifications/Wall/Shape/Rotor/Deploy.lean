module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match.Plain

/-!
# Rotation deployment

Composition coherence for the actor formula on an aspect: see `Spun`.
Works for any tags related by rotor input map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {L L' : R.Alg}

namespace Match

private lemma actActor {m : ℕ∞} {q : S.inputs L} {a b : S.Actor m L}
    (ha : a.Fits q) (hb : b.Fits q) (e : a = b) (x : S.atlas m L) :
    ha.act x = hb.act x := by
  subst b; rfl

variable (r : S.Rotor) {O : Layer S} {T : Trait S}
  (M : Model O T) {m : ℕ} (le : (m : ℕ∞) ≤ O.level)

/-- Actor transport at given tags. The conditions on the source pair
only test the payload, even modulo the level of comparison. -/
structure Spun (q : S.inputs L) (x y : M.space L) (a : S.Actor O.level L)
    (b : r.dst.Actor m L) : Prop where
  fits : a.Fits q
  base : M.flexBase.app y = M.flexBase.app x
  face : (view M le).app y = (fits.lower le).act ((view M le).app x)
  envoy_eq : b = envoy r M le x a

namespace Spun
variable {r M le} {q : S.inputs L} {x y z : M.space L}
  {a a' : S.Actor O.level L} {b b' : r.dst.Actor m L}

lemma fits_right (h : Spun r M le q x y a b) : b.Fits (r.input.app q) :=
  h.envoy_eq.symm ▸ r.fits_actor (h.fits.lower le) _

lemma unique (h : Spun r M le q x y a b) (h' : Spun r M le q x y a b') : b = b' :=
  h.envoy_eq.trans h'.envoy_eq.symm

lemma mul (h' : Spun r M le q y z a' b') (h : Spun r M le q x y a b) :
    Spun r M le q x z (a'*a) (b'*b) := by
  refine ⟨h'.fits.mul h.fits, h'.base.trans h.base, ?_, ?_⟩
  · rw [h'.face,h.face, ← Actor.Fits.act_mul]
    apply actActor
    exact (map_mul ..).symm
  · rw [h.envoy_eq,h'.envoy_eq]
    unfold envoy
    rw [map_mul,r.actor_mul (h.fits.lower le),h.face]

lemma map (h : Spun r M le q x y a b) (f : L ⟶ L') :
    Spun r M le (S.inputs.map f q) (M.space.map f x) (M.space.map f y)
      (Actor.map f a) (Actor.map f b) := by
  refine ⟨h.fits.map f, ?_, ?_, ?_⟩
  · rw [M.flexBase.naturality,M.flexBase.naturality,h.base]
  · rw [(view M le).naturality,(view M le).naturality,h.face, Actor.Fits.map_act]
    apply actActor
    exact (Actor.lower_map ..).symm
  · rw [h.envoy_eq,map_envoy]

lemma of_lift (r : S.Rotor) (le : (m : ℕ∞) ≤ O.level) (ha : a.Fits q)
    {g} (e : M.map.app y = O.lift q a (M.map.app x) ha g) :
    Spun r M le q x y a (envoy r M le x a) :=
  let h := follows M le ha (g := g) e
  ⟨ha,h.1,h.2,rfl⟩

lemma transports (h : Spun r M le q x y a b) {g} :
    (arrival r M le).app y =
      (Layer.plain r.dst m).lift _ b ((arrival r M le).app x) h.fits_right g := by
  obtain ⟨ha,h1,h2,rfl⟩ := h
  exact (goes r M le ha ⟨h1,h2⟩ rfl (g := g) _).symm

end Spun

variable {r} {A : Ordnance S} {B : Ordnance r.dst}

lemma aspect_spun (H : r.Match A B) (M : Model O A.T) (le : (m : ℕ∞) ≤ O.level)
    (a : (M.gd.restrict (𝟙 _)).arr L) :
    Spun r M le (M.input.app a.left) a.left a.right a.val.actor
      ((H.aspect M le).map.arr.app a).actor := by
  rw [aspect_actor]
  have s : M.gd.src.app a.val = a.left := a.edge.src
  have t : M.gd.tgt.app a.val = a.right := a.edge.tgt
  rw [← s, ← t]
  obtain ⟨h1,h2⟩ := follows_arrow M le a.val
  exact ⟨a.val.fits,h1,h2,rfl⟩

end Match

lemma allowed_input (r : S.Rotor) {q : S.inputs L} {t : R.Coord L}
    (h : Allowed t q) : Allowed t (r.input.app q) := by
  intro _ f hf
  rw [← r.input.naturality, h f hf, input_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
