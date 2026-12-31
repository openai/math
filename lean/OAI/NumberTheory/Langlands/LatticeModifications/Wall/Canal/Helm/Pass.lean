module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Boards
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.EbbPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Incline

/-!
# A helm grounds an actual leg.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Lamp Portico
variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {O : Layer S} {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {n : ℕ} {P : Arch M (.plain S' n) B.T src} {c : Current S S'} {dot : Bows S S'}
  {X : A.Rig} {Y : (mate A B).Rig}
  {V : Space R.k} {v : V ⟶ X.M.space} {Q : Portico X.M Y.M v} {s : Shift X.M v M src}
  (h : Helm P Q s dot X.r.scan Y.r.scan)

include h

lemma Helm.call [PlateauAPI R] [VNearAPI R.k] {rel : (mate A B).Call → A.Call → Prop}
    (hear : P.Hears id dot rel) {a b} (ha : a.Available) (hb : b.Available) (e : rel b a)
    (d) :
    a.run X (Q.fee d) = b.run Y d := by
  have : IsLocalRing a.F.ring := inferInstanceAs (IsLocalRing (unitBall a.F.K))
  obtain ⟨x,hx⟩ := (X.nice.toValid.arrives X.r ha.scale a.p a.d).exists
  have t : ¬ IsUnit (X.M.param.val x) := by
    rw [show X.M.param.val x = a.t from hx.param]
    exact fun hu => ha.2.ne (unitBall.isUnit_iff.mp hu)
  obtain ⟨u,rfl⟩ := Q.cover.local_lift t
  obtain ⟨p,data,mark,eq⟩ := hear.pre s a b ha hb e u hx.param hx.data
  have hy : Y.M.Arrived Y.r a.t p a.d (Q.tgt.app u) := by
    refine ⟨(congrArg _ (Q.base u)).trans hx.param, h.image data, ?_⟩
    let z : X.M.port v R.home :=
      ⟨(⟨(_,X.r.pick a.p.badge.inspector a.d),
        (X.M.map.naturality ..).trans hx.pick⟩,_),(v.naturality ..).symm⟩
    have m : Meets dot a.p.badge.inspector p.badge.inspector :=
      .inl ⟨_,_,mark,rfl,rfl⟩
    have l := h.down data a.F.red z _ _ a.d rfl m rfl p.red
    rw [← Y.M.map.naturality, ← Q.tgt.naturality]
    exact (Q.top_eq z).symm.trans (congrArg Subtype.val l)
  rw [← eq,Call.run,Call.run]
  change _ = Y.M.measure _ a.t p a.d d
  erw [Model.measure_spec ha.scale (X.nice.toValid.arrives _ ha.scale _ _) hx,
    Model.measure_spec ha.scale (Y.nice.toValid.arrives _ ha.scale _ _) hy,
    LinearMap.smul_apply,LinearMap.smul_apply]
  exact congrArg _ (Q.eval_fee (a.F.valEnv ha.scale) u (hx.touch ha.scale).hx d)

lemma Helm.pass
    [VNearAPI R.k] [ChartedAPI R.k] [PlateauAPI R] [Counter.TunnelAPI R.toGround]
    {σ τ : Type} [Finite σ] [Finite τ] {E : A.Edition τ} {d : Dial S' σ}
    {g : Chord (mate A B) σ A τ}
    (a : A.Body) (b : (mate A B).Body)
    (r : Runs c P) (w : Paired c dot) (thin : Narrow c B.T)
    (pin : E.Pinches d g.width P) (hear : P.Hears id dot g.call)
    (y : ((mate A B).alcove d).shelf.Active Y) (x : E.chart.shelf.Active X) :
    ∃ k : Sail g y x, Boards c dot P k := by
  have t := incline_tunnel (Y := Y.cell) (X := X.cell)
    a b (ebb_pinches pin (b.pos Y.cell) h.deep) x.ok h.reflects
  refine ⟨{ map := ⟨g.width,Q.fee⟩, base := rfl, good := ?_,
            lit := fun _ hw => pin.lit hw, run := fun l k => h.call hear k l },
          w,r,⟨_,_,Q,s,h,rfl,t⟩,h.trace r w thin Y.nice.toValid⟩
  exact Counter.TunnelAPI.good t (a.day X.cell).sees

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
