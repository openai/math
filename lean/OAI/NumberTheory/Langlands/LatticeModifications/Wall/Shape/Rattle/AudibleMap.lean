module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.JointsActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.RivetsMap
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Whisper
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Exchange of actors on wall atlases

Given two pairs of joined points and an old actor relating the first components,
there is a new actor relating the second components and riveting with the old
actor (`Rivets`). This is after lowering level, losing two digits. Any two
such actors agree after losing one digit.

Separately, riveting with a given actor lifts along level projections
(without data of the vertices to act on).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open CategoryTheory
open Profile Exchange

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  {A B : R.Alg} {q : S.inputs A} {q' : r.dst.inputs A}
  {l m : ℕ∞}

open Changes.Fit (actor)

/-- Full tiles at the active slots. -/
def Spaced (q : S.inputs A) : Prop :=
  ∀ i a (h : (r.tip i).info = some a),
    ∃ T : Tile R.p (R.Coord A), T.Good ∧
      T.γ = R.p - WittVector.teichmuller R.p (q (r.left h)) ∧
      T.α = R.p - WittVector.teichmuller R.p (q (r.right h))

variable {r}

private lemma flutter (g : r.Spaced q) (le : l+2 ≤ m) {i : R.I} {a}
    (h : (r.tip i).info = some a) :
    Flutter (JetRing.lower (le_self_add.trans le))
      (S.tags m q (r.left h)) (S.tags m q (r.right h)) := by
  obtain ⟨T,good,hg,ha⟩ := g i a h
  unfold tags Ground.tag
  rw [← hg,← ha]
  exact good.flutter_lower le (congrArg _ hg) (congrArg _ ha)

section
variable {u v : S.Actor m A} (hu : u.Fits q) (hv : v.Fits q)

private lemma actor_ext (h : ∀ i, actor hu i = actor hv i) : u = v :=
  funext fun i => Prod.ext
    (funext fun j => congrArg (fun a => (a.1 j).val) (h i))
    (by have k := congrArg Prod.snd (h i); exact k)

private lemma tagsLower (q : S.inputs A) (le : l ≤ m) (i : R.I) (j) :
    JetRing.lower le (S.tags m q ⟨i,j⟩) = S.tags l q ⟨i,j⟩ :=
  R.lower_tag ..

private lemma actor_lower (le : l ≤ m) (i) :
    actor (hu.lower le) i =
      Actors.map _ (tagsLower q le i) (actor hu i) := rfl

private lemma exists_actor (p : ∀ i, (S.profile i).Actors (fun j => S.tags m q ⟨i,j⟩)) :
    ∃ (u : S.Actor m A) (hu : u.Fits q), actor hu = p :=
  ⟨fun i => (fun j => ((p i).edge j).val,(p i).close),
    fun i j => ((p i).edge j).property,rfl⟩

private lemma slotAct (x : S.atlas m A) (i) :
    hu.act x i = Actors.act (twist R m A) (actor hu i) (x i) := rfl

private lemma inSlot {x x' : S.atlas m A} (xu : hu.act x = x') (i) :
    Actors.act (twist R m A) (actor hu i) (x i) = x' i := by rw [← slotAct hu,xu]

end

variable {u : S.Actor m A} {v : r.dst.Actor m A}
  {x x' : S.atlas m A} {y y' : r.dst.atlas m A}
  (hu : u.Fits q) (hv : v.Fits q') (eq : r.Matches q q')
include eq

lemma Joins.act (j : r.Joins q x y) (h : r.Rivets u v) :
    r.Joins q (hu.act x) (hv.act y) :=
  fun i => (j i).act (eq.tags m i) (twist ..) ((rivets_iff hu hv).mp h i)

lemma Rivets.coheres (h : r.Rivets u v) (xu : hu.act x = x') (yv : hv.act y = y')
    {i : R.I} {a} (k : (r.tip i).info = some a) :
    (r.square k x y).Coheres (r.square k x' y')
      (Tip.leftEdge k (actor hu i)) (Tip.rightEdge k (actor hu i))
      (Tip.newLeft (tag := fun j => S.tags m q ⟨i,j⟩)
        (tag' := fun j => r.dst.tags m q' ⟨i,j⟩) k (eq.tags m i) (actor hv i))
      (Tip.newRight (tag := fun j => S.tags m q ⟨i,j⟩)
        (tag' := fun j => r.dst.tags m q' ⟨i,j⟩) k (eq.tags m i) (actor hv i)) :=
  ((rivets_iff hu hv).mp h i).coheres (twist R m A) k (eq.tags m i)
    (inSlot hu xu i) (inSlot hv yv i)

lemma unique_rivets {w : r.dst.Actor m A} (hw : w.Fits q')
    (h : r.Rivets u v) (k : r.Rivets u w)
    (xu : hu.act x = x') (yv : hv.act y = y') (yw : hw.act y = y')
    (le : l+1 ≤ m) :
    Actor.lower (le_self_add.trans le) v = Actor.lower (le_self_add.trans le) w := by
  refine actor_ext (hv.lower _) (hw.lower _) ?_
  intro i
  rw [actor_lower hv,actor_lower hw]
  exact Tip.unique_rivets_map _ _ (eq.tags m i) (twist R m A)
    (fun _ _ => hush_lower _ le) (inSlot hu xu i)
    ((rivets_iff hu hv).mp h i) ((rivets_iff hu hw).mp k i)
    (inSlot hv yv i) (inSlot hw yw i)

lemma exists_rivets
    (g : r.Spaced q) (le : l+2 ≤ m)
    (j : r.Joins q x y) (j' : r.Joins q x' y') (xu : hu.act x = x') :
    ∃ (w : r.dst.Actor l A) (hw : w.Fits q'),
      r.Rivets (Actor.lower (le_self_add.trans le) u) w ∧
      hw.act ((r.dst.forget (le_self_add.trans le)).app y) =
        (r.dst.forget (le_self_add.trans le)).app y' := by
  have h := le_self_add.trans le
  have slot (i) :
      ∃ w : (r.dst.profile i).Actors (fun k => r.dst.tags l q' ⟨i,k⟩),
        (r.tip i).Rivets (actor (hu.lower h) i) w ∧
        Actors.act (twist R l A) w ((r.dst.forget h).app y i) =
          (r.dst.forget h).app y' i := by
    rw [actor_lower hu]
    exact Tip.exists_rivets_map (JetRing.lower h) (tagsLower q h i)
      (eq.tags l i) (twist R m A) (fun _ k => flutter g le k)
      (twist R l A) (twist_intertwine _ _ (R.lower_twist h))
      (j i) (j' i) (inSlot hu xu i)
  choose p hp kp using slot
  obtain ⟨w,hw,e⟩ := exists_actor p
  refine ⟨w,hw,(rivets_iff (hu.lower h) hw).mpr ?_,?_⟩
  · intro i; rw [e]; exact hp i
  · funext i
    rw [slotAct hw,e]
    exact kp i

omit eq

private lemma surj_of_local {n : ℕ} {E : Type} {P : Profile n E}
    {C D : Type} [CommRing C] [CommRing D] {f : C →+* D}
    (hf : Function.Surjective f) (hl : IsLocalHom f)
    {tag : P.Panel → C} {tag' : P.Panel → D}
    (e : ∀ i, f (tag i) = tag' i) :
    Function.Surjective (Actors.map f e) := by
  intro w
  choose p hp using fun j => Step.Edge.map_surjective hf hl (e j) (w.edge j)
  obtain ⟨c,hc⟩ := Step.surjective_map_gauge hf hl w.close
  exact ⟨(p,c),Actors.ext hp hc⟩

open JetRing in
lemma surj_slot {n p : ℕ} [Fact p.Prime] {E : Type} {P : Profile n E}
    {C : Type} [CommRing C] [AG.ZeroCast C p]
    {tag : P.Panel → JetRing p m C} {tag' : P.Panel → JetRing p l C}
    (le : l ≤ m) (e : ∀ i, lower le (tag i) = tag' i) :
    Function.Surjective (Actors.map (lower le) e) := by
  rcases eq_or_lt_of_le (show 0 ≤ l from bot_le) with hl | hl
  · subst l
    intro w
    exact ⟨1,Subsingleton.elim ..⟩
  refine surj_of_local ?_ ⟨?_⟩ e
  · intro t
    obtain ⟨t,rfl⟩ := of_surjective t
    exact ⟨of t,lower_of ..⟩
  · intro t
    rw [isUnit_iff hl,isUnit_iff (hl.trans_le le) t,residue_lower]
    exact id

lemma lift_fits {z : S.Actor l A} (hz : z.Fits q) (le : l ≤ m) :
    ∃ u : S.Actor m A, u.Fits q ∧ Actor.lower le u = z := by
  choose p hp using fun i => surj_slot le (tagsLower q le i) (actor hz i)
  obtain ⟨u,hu,e⟩ := exists_actor p
  refine ⟨u,hu,actor_ext (hu.lower le) hz ?_⟩
  intro i
  rw [actor_lower hu,e,hp]

include eq hu

lemma lift_rivets {z : r.dst.Actor l A} (hz : z.Fits q') (le : l ≤ m)
    (g : r.Rivets (Actor.lower le u) z) :
    ∃ w : r.dst.Actor m A, w.Fits q' ∧ r.Rivets u w ∧ Actor.lower le w = z := by
  have gi := (rivets_iff (hu.lower le) hz).mp g
  have gi' (i) : (r.tip i).Rivets (Actors.map _ (tagsLower q le i) (actor hu i)) (actor hz i) := by
    rw [← actor_lower hu]
    exact gi i
  choose p hp kp using fun i =>
    Tip.lift_rivets _ _ (tagsLower q' le i) (eq.tags m i) (gi' i) (surj_slot le _)
  obtain ⟨w,hw,e⟩ := exists_actor (q := q') (m := m) p
  refine ⟨w,hw,(rivets_iff hu hw).mpr ?_,actor_ext (hw.lower le) hz ?_⟩
  · intro i; rw [e]; exact hp i
  · intro i; rw [actor_lower hw,e]; exact kp i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
