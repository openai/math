module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RattleRoofBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Joins.RattlePilot

/-!
# Arrivals carry through roof charts; here the full-level joins for actual trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ}
  {F : FieldOver R.toGround} {t : unitBall F.K}
  {C : Scene S F} {D : Scene r.dst F}

namespace Model.RattleVisit

variable {T : Trait S} {p : Pilot S F}

lemma flexBase {O : Layer S} {M : Model O T} {z}
    (h : M.RattleVisit t p z) : M.flexBase.app z = F.coord t :=
  (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).injective
    (h.param.trans (F.proj_coord t).symm)

lemma spool {M : Model (Layer.plain S 1) T} {z}
    (h : M.RattleVisit t p z) (k : 1 ≤ m) :
    ∃ u, (M.spoolMap k).map.app u = z ∧ (M.spool k).RattleVisit t p u := by
  refine ⟨⟨(z,M.flexBase.app z,(S.forget le_top).app p.data), ?_⟩,rfl,h.param,rfl⟩
  exact Prod.ext rfl (h.data.trans (Shape.forget_forget ..).symm)

end Model.RattleVisit

namespace Ordnance.Active
open Shape

lemma coord_reg (h : A.Active C t) : IsRegular (F.coord t) := by
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro a ha
  let g := core.proj R.p F.ring
  apply (ConcreteCategory.bijective_of_isIso g).injective
  rw [show g 0 = 0 from map_zero g.hom]
  have ht : (t : F.ring) ≠ 0 := h.nonzero
  refine (mul_eq_zero.mp ?_).resolve_right ht
  rw [← F.proj_coord t]
  exact (map_mul g.hom ..).symm.trans (by rw [ha,map_zero])

lemma kindled (h : A.Active C t) {o : r.Spark A} (ho : o.Valid) (e : S.inputs F.ring) :
    o.Kindled (F.coord t) e := by
  have := F.local_red
  exact ho.kindled_of_local _ _ F.red (F.red_coord _ h.small)

def air (h : A.Active C t) : S.inputs F.ring :=
  attenuate (R.margin 0 (F.coord t)) h.drift

lemma nudge_air (h : A.Active C t) : A.T.nudge A.N 0 (F.coord t) h.air = h.q :=
  A.T.nudge_margin ..

lemma spaced (h : A.Active C t) {o : r.Spark A} (ho : o.Valid) : r.Spaced h.q := by
  rw [← h.nudge_air]
  exact ho.spaced (h.kindled ho _) h.coord_reg

lemma q_none (h : A.Active C t) (i) (hi : A.N i = none) :
    A.T.input.app (F.coord t) i = h.q i := by
  unfold q Trait.adjust Trait.offset
  rw [hi]
  change _ = A.T.eval _ _ + 0 * _
  rw [zero_mul,add_zero]
  rfl

end Ordnance.Active

namespace Shape.Rattle

def Hot.sew (z : r.Hot) (x : C.Framed) (y : D.Framed) : Square R.n R.E F.W :=
  (r.square z.h x.pilot.data y.pilot.data).map (R.unjet F.ring)

structure BridgePlay (r : S.Rattle) {D : Scene r.dst F}
    (h : A.Active C t) (x : C.Framed) (y : D.Framed) : Prop where
  joins : r.Joins h.q x.pilot.data y.pilot.data
  tied : r.Tied x.strings y.strings
  badge : y.pilot.badge.g = x.pilot.badge.g
  sash (z : r.Hot) : z.Sashed x.strings y.strings (z.sew x y)

variable {o : r.Spark A}

lemma play (ho : o.Valid) (h : A.Active C t) (a : r.Agrees C D)
    (x : C.Framed) (p : 0 < n) (l : n + 1 ≤ m)
    {u : S.atlas ⊤ F.ring} {v} (j : r.Joins h.q u v)
    (e : (S.forget (le_top (a := (m : ℕ∞)))).app u = (S.forget le_top).app x.pilot.data) :
    ∃ y : D.Framed, r.BridgePlay h x y ∧
      (r.dst.forget (le_top (a := (n : ℕ∞)))).app v = (r.dst.forget le_top).app y.pilot.data := by
  obtain ⟨y,j,e⟩ := j.adjust (h.spaced ho).braced (l := n)
    (by exact_mod_cast p) (by exact_mod_cast l) le_top e.symm
  obtain ⟨y,rfl,c,tie,sash⟩ := j.pilot h.at_q a
  refine ⟨y,⟨j,tie,funext (fun i => ?_),fun z => sash z.i z.a z.h⟩,e.symm⟩
  rw [Scene.Framed.pilot_g,Scene.Framed.pilot_g,c]

variable {M : Model (Layer.plain S m) A.T}

def Airlock.rise (c : r.Airlock A M) (n : ℕ) : c.bed ⟶ r.dst.atlas n :=
  c.visitor ≫ c.y ≫ r.dst.forget le_top

lemma Airlock.Good.bed_play {c : r.Airlock A M} (g : c.Good o)
    (ho : o.Valid) (p : 0 < n) (l : n + 1 ≤ m)
    (h : A.Active C t) (a : r.Agrees C D)
    (x : C.Framed) {z} (vis : M.RattleVisit t x.pilot z) :
    ∃ (y : D.Framed) (v : c.bed F.ring), r.BridgePlay h x y ∧
      c.site.app v = (z,h.drift) ∧
      (c.rise n).app v = (r.dst.forget le_top).app y.pilot.data := by
  have f : F.red (M.param.val z) = 0 := by
    have eq := congrArg (fun q => q.hom (M.flexBase.app z)) (core.map_proj R.p F.red)
    change core.proj R.p _ (R.line.map F.red (M.flexBase.app z)) = F.red (M.param.val z) at eq
    rw [← eq,vis.flexBase,F.red_coord _ h.small]
    exact map_zero (core.proj R.p _).hom
  obtain ⟨v,e,left,j⟩ := g.visit z (fun u => (u.map F.red.hom).ne_zero f) h.drift
  rw [vis.flexBase] at j
  obtain ⟨y,q,w⟩ := play ho h a x p l j (left.trans vis.data)
  exact ⟨_,_,q,e,w⟩

lemma Airlock.target (c : r.Airlock A M) (e : (n:ℕ∞) ≤ m) {G} (u : c.coax.U G) :
    ((c.coax.target e).app u).2 = (r.dst.forget le_top).app (c.y.app (c.inlet.app u)) :=
  forget_forget ..

namespace Beacon

variable (b : Beacon o)

lemma bridge (h : A.Active C t) (a : r.Agrees C D)
    (x : C.Framed) {z} (vis : b.M.RattleVisit t x.pilot z) :
    ∃ y : D.Framed, r.BridgePlay h x y := by
  obtain ⟨_,_,v⟩ := vis.spool (by decide : 1 ≤ 2)
  obtain ⟨_,_,q,_⟩ := (b.good _).bed_play b.sound.valid (n := 1) (by decide) le_rfl h a x v
  exact ⟨_,q⟩

lemma floats [ChartedAPI R.k] (mb : r.Match A B) (p : 1 ≤ n)
    (e : n+3 ≤ m) (ex : r.Exact A.N) : (b.roll mb p e).Floats := by
  intro F t C D x h a u vis
  let hm : 1 ≤ m := by omega
  let c := b.air hm
  have g : c.Good o := b.good hm
  have j := g.inlet_joins u
  have ht : c.coax.t.app u = F.coord t := vis.flexBase
  rw [ht] at j
  replace j := j.congr (q₂ := h.q) fun i v s =>
    ⟨h.q_none _ (ex i v s).1,h.q_none _ (ex i v s).2⟩
  have l : n+1 ≤ m := by omega
  obtain ⟨y,q,w⟩ := play b.sound.valid h a x p l j ((g.inlet_x u).trans vis.data)

  have le : (n:ℕ∞) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  exact ⟨y,q.tied,q.badge,vis.param,(c.target le u).trans w⟩

end Beacon

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
