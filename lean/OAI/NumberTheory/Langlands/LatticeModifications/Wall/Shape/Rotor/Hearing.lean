module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Hears.Audition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Pinches.Pinch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.RecutPost
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Price

/-!
# Aspect hears responding calls

A responding low pilot is run-equivalent (on all rigs) to one
whose frames rotate from the high pilot. Their badges are then
related by `Halo`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open _root_.CategoryTheory AG Profile
variable {R : Roster} {S : Shape R} {r : S.Rotor} {A : Ordnance S}
  {B : Ordnance r.dst} {L : R.Alg}
  {F : FieldOver R.toGround} {C : Scene S F} {D : Scene r.dst F}
  {i : R.I}

lemma beckons_exists (ag : r.Agrees C D) (x : (C.tags i).Framed) :
    ∃ y : (D.tags i).Framed, r.Beckons x y := by
  rcases Nat.eq_zero_or_pos (S.profile i).word.length with h|h
  · exact beckons_empty h x
  have d : (r.wheel i).StepData Witt.frob Witt.Frame.frob (C.tags i) (D.tags i) :=
    { pos := h
      uses := ⟨rfl,rfl,rfl⟩
      uses' := ⟨rfl,rfl,rfl⟩
      leg := fun j => ag ⟨i,.inl j⟩
      aux := fun j => by
        have e := ag ⟨i,.inr j⟩
        rw [lap,zpow_zero] at e
        exact e }
  obtain ⟨y,dy,s⟩ := d.hasFrame x
  refine ⟨y,dy,fun j k => ?_, fun j k => ?_, fun e => (Nat.ne_zero_of_lt h e).elim⟩
  · have f := s j
    rw [k,Gauge.wind_zero] at f
    exact f
  · have f := s j
    rw [k,d.uses.wind_one] at f
    exact f

lemma posts_score (b : Badge S L) i j :
    b.posts i j = (b.score i).latFrame j.succ := by
  rw [Tags.Framed.latFrame, show (S.rationalTags L i).z = _ from
    funext fun i => Tags.rational_z ..]
  rfl

lemma pilot_posts (x : C.Framed) i j :
    x.pilot.badge.posts i j = Gauge.map F.residueFrame ((x i).latFrame j.succ) := by
  rw [posts_score,x.pilot_score]
  exact Tags.Framed.map_latFrame ..

lemma beckons_halo {x : C.Framed} {y : D.Framed}
    (b : ∀ i, r.Beckons (x i) (y i)) :
    r.Halo y.pilot.badge x.pilot.badge where
  matrix := by
    rw [← x.pilot.red,← y.pilot.red,beckons_pilot b]
    exact ((r.matrix ⊤).naturality ..).symm
  steady i j k := by rw [pilot_posts,pilot_posts,(b i).steady _ k]
  turn i j k := by
    rw [pilot_posts,pilot_posts,(b i).step _ k]
    exact (C.residueMap i).F _
  idle i h := by rw [x.pilot_g,y.pilot_g,(b i).empty h]

variable [PlateauAPI R]

/-- Relating calls fixes an exact rotation of the high pilot,
with the same runs as the low pilot. -/
lemma Responds.exactRotation {σ : A.D.Stone → B.D.Stone} {lo hi}
    (e : r.Responds σ lo hi) (m : r.Mild) :
    ∃ p : Pilot r.dst hi.F, p.data = (r.matrix ⊤).app hi.p.data ∧
      r.Halo p.badge hi.p.badge ∧
      ∀ X : B.Rig, (⟨hi.F,hi.t,p,σ hi.d⟩ : B.Call).run X = lo.run X := by
  obtain ⟨F,t,C,D,x,y,d,-,a,g,G,rfl,rfl⟩ := e
  obtain ⟨z,b⟩ : ∃ z : D.Framed, ∀ i, r.Beckons (x i) (z i) :=
    Classical.skolem.mp fun i => beckons_exists g (x i)
  refine ⟨z.pilot,beckons_pilot b,beckons_halo b,fun X => ?_⟩
  have h := (a.calibrated X).reads y.strings (σ d)
  exact (h z (gyrates_unique m (beckons_gyrates g b) G)).trans (h y rfl).symm

lemma Match.aspect_hears {O : Layer S} {m : ℕ}
    (h : r.Match A B) (M : Model O A.T) (le : (m : ℕ∞) ≤ O.level) (σ) :
    (h.aspect M le).Hears (A := A) (B := B) σ r.Halo (r.Responds σ) := by
  intro hi lo _ _ e u _ e'
  obtain ⟨p,d,b,w⟩ := e.exactRotation h.mild
  refine ⟨p, ?_, b,w⟩
  change O.base.app (M.map.app u) = _ at e'
  change (r.matrix m).app ((S.forget le).app (O.base.app (M.map.app u))) = _
  rw [e', S.forget_forget, r.matrix_forget,d]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

/-!
## Aspect on the special port

Raw payload rotates, and chamber prices transfer.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open _root_.CategoryTheory AG Lab
namespace Match
variable {R : Roster} {S : Shape R} {r : S.Rotor} {A : Ordnance S}
  {B : Ordnance r.dst} {L : R.Alg} {m : ℕ} {O : Layer S}
  (h : r.Match A B) (M : Model O A.T) (le : (m : ℕ∞) ≤ O.level)

lemma aspect_spActor (a : (M.foyer (𝟙 _)).arr L) :
    ((h.aspect M le).spMap.arr.app a).actor =
      r.actor ((view M le).app a.left.val.2) (Actor.lower le a.val.actor) := by
  rw [Portico.sp_actor, aspect_actor]
  exact congrArg (fun c => envoy r M le a.left.val.2 c) (Actor.lower_refl _)

lemma aspect_base (x : M.port (𝟙 _) L) :
    (view M le).app x.val.2 =
      (S.forget le).app (M.special.base.app x.val.1) := by
  rw [show x.val.2 = M.spIncl.app x.val.1 from x.2.symm]
  exact congrArg (fun y => (S.forget le).app (O.base.app y)) x.val.1.2

lemma aspect_payload :
    r.Payload ((M.special.gd.restrictMap (M.gate (𝟙 _))).trans M.special.baseMap)
      ((h.aspect M le).topMap.trans (Layer.plain r.dst m).spBaseMap) := by
  refine ⟨le, Space.hom_ext fun K a => Reframe.Arrow.ext ?_ ?_⟩
  · let f := (h.aspect M le).topMap.trans (Layer.plain r.dst m).spBaseMap
    refine (f.src a).trans ?_
    change (r.matrix m).app ((view M le).app a.left.val.2) =
      (r.matrix m).app ((S.forget le).app (M.special.base.app a.val.src))
    rw [aspect_base, show a.val.src = a.left.val.1 from a.edge.1]
  · change Actor.lower le_rfl (Actor.lower le_rfl ((h.aspect M le).spMap.arr.app a).actor) =
      r.actor ((S.forget le).app (M.special.base.app a.val.src))
        (Actor.lower le (Actor.lower le_rfl a.val.actor))
    rw [Actor.lower_refl,Actor.lower_refl,Actor.lower_refl,aspect_spActor,aspect_base,
        show a.val.src = a.left.val.1 from a.edge.1]

lemma aspect_pinches (pos : 1 ≤ m) {σ τ : Type} [Finite σ]
    {d : Dial r.dst σ} {e : Dial S τ} {g}
    (i : (r.symm.dial d).Includes e g) :
    (A.chamber e).Pinches d g (h.aspect M le) where
  nonneg := i.nonneg
  lit := i.lit
  eq w := by
    have pos' : (1 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast pos
    refine ⟨e.price M.special (rx g w), ?_, fun X _ f _ _ =>
      e.pull_price f.special (pos'.trans le) _⟩
    change EPicR.pull _ (M.special.hrz (e.width _)) = _
    rw [i.equals]
    exact (h.mild.hrz M.special _ (M.special.gd.restrictMap (M.gate (𝟙 _))) (h.aspect M le).spMap le pos'
      (fun a => ⟨_, h.aspect_spActor M le a⟩) (d.width w)).symm

end Match

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
