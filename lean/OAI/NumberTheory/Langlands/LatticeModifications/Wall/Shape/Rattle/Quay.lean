module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageSurvey
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleTrip
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasGear
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Catch

/-!
## Old and new voyages of an exchange fit into the gear
-/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {A : R.Alg} [PerfectRing A R.p] {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}

private lemma beam_station (i : R.I) (x : S.atlas ⊤ A) (v) :
    R.station (S.columns x i v * (VertexData.map (R.jetRat A) (x i)).beam v) =
      R.station (S.columns x i v) := by
  rw [R.station_mul,VertexData.beam_map,R.station_int]
  rfl

lemma Joins.station (j : r.Joins 0 x y)
    (i : R.I) (v : (S.profile i).Vertex) (h : (r.tip i).Keeps v) :
    R.station (S.columns x i v) =
      R.station (r.dst.columns y i ((r.tip i).vertex v)) := by
  have eq :=
    ((j i).map (R.jetRat A) fun _ => R.jetRat_tag_zero).travel
      (w := fun _ => Laurent.pu ..) (fun _ => rfl) v h
  by_cases w : (r.tip i).Wind v
  · exact congrArg _ (eq.1 w)
  have c : (r.tip i).Cool v := by
    unfold Tip.Wind at w
    push Not at w
    obtain ⟨a,ha,e⟩ := w
    simp [Tip.Cool,ha,e]
  rw [←beam_station, ←beam_station _ y]
  exact congrArg _ (eq.2 c)

variable {m l l' : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m l')

lemma Joins.trimLamp (j : r.Joins 0 x y) :
    (S.trimmings k).app ((S.forget le_top).app x) =
      (r.dst.trimmings k').app ((r.dst.forget le_top).app y) := by
  funext i
  rw [S.trim_lamp,r.dst.trim_lamp]
  apply (perfection.proj_bijective R.p).1
  rw [S.proj_lamp,r.dst.proj_lamp]
  unfold backLamp
  exact congrArg (fun g => Far.dimmer
    (MatUnit.map WittVector.constantCoeff ((Gauge.map (R.unjet A) g) ()))) ((j i.1).aux i.2)

set_option backward.isDefEq.respectTransparency.types false in
lemma Joins.gearFill
    (j : r.Joins 0 x y)
    {i : R.I} {a : TipData R.n R.E} (h : (r.tip i).info = some a) :
    ∃ z : uGear R.p R.k R.σ a.pre [a.x,a.y] [a.y,a.x] a.post m A,
      (uGear.fst ..).app z =
        (S.voyage k i ((r.tip i).src h)).app ((S.forget le_top).app x) ∧
      (uGear.snd ..).app z =
        (r.dst.voyage k' i ((r.tip i).tgt h)).app ((r.dst.forget le_top).app y) := by
  let X := (S.voyage k i ((r.tip i).src h)).app ((S.forget le_top).app x)
  let Y := (r.dst.voyage k' i ((r.tip i).tgt h)).app ((r.dst.forget le_top).app y)
  have p : S.Survey x i X := S.survey ..
  have q : r.dst.Survey y i Y := r.dst.survey ..
  have column (n) (hn : n ≤ (S.profile i).word.length)
      (cold : n ≠ a.pre.length + 1) : X.path.v n = Y.path.v n := by
    let v := (⟨n, Nat.lt_succ_of_le hn⟩ : (S.profile i).Vertex)
    exact (p.vertex v).trans ((j.station i v (((r.tip i).keeps_some h _).mpr cold)).trans
      (q.vertex _).symm)
  refine uGear.mk (A := a.pre) (u := [a.x,a.y]) (v := [a.y,a.x]) (B := a.post)
    X Y (p.base.trans q.base.symm) ?_ ?_ ?_
  · rw [p.clutch,q.clutch,p.base,q.base,j.trip]
  · refine Path.ext fun n => ?_
    rw [Path.left_v,Path.left_v]
    exact column _ (by rw [(r.tip i).src h]; simp) (by omega)
  · refine Path.ext_of_le fun n hn => ?_
    simp only [Path.right_v,List.length_cons,List.length_nil]
    exact column _ (by rw [(r.tip i).src h]; simp; omega) (by omega)


lemma launch {i : R.I} {v w : List (Step R.n R.E)} {s : ℕ∞}
    (hv : (S.profile i).word = v) (hw : (r.dst.profile i).word = w)
    (hs : S.throttle m = s) (hs' : r.dst.throttle m = s)
    (x : (S.gd l).arr A) (y : (r.dst.gd l').arr A)
    (e : (Actor.lower (min_le_left l l') x.actor i).2 =
      (Actor.lower (min_le_right l l') y.actor i).2) :
    ((S.voyageMap k i hv hs).arr.app x).val.1 =
      ((r.dst.voyageMap k' i hw hs').arr.app y).val.1 := by
  obtain ⟨x,rfl⟩ := S.up_arrow k.right_pos x
  obtain ⟨y,rfl⟩ := r.dst.up_arrow k'.right_pos y
  rw [S.voyage_arrow _ _ _ _ _ _ x.fits rfl,
    r.dst.voyage_arrow _ _ _ _ _ _ y.fits rfl]
  have les : s ≤ min l l' := le_min (hs ▸ k.spare) (hs' ▸ k'.spare)
  refine Roster.Rings.lower (R.rings_int ?_) les
  change (Actor.lower (min_le_left l l') (Actor.lower le_top x.actor) i).2 =
    (Actor.lower (min_le_right l l') (Actor.lower le_top y.actor) i).2 at e
  rw [Actor.lower_lower,Actor.lower_lower] at e
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
