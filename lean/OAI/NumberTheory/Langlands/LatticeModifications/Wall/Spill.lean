module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Propagating fees and radius

Aperture and local weakness propagate to refinement. Readings agree.
For Drip and Pumped, the shade must have stabilized at the initial level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

open _root_.CategoryTheory

def Badge.Settled (b : Badge S R.home) (l : ℕ) : Prop :=
  ∀ (m : ℕ) (h : (l : ℕ∞) ≤ m), ptMap (S.forget h) ⁻¹' b.shade l = b.shade m

namespace Ordnance.Rig
variable {X Y : A.Rig} {d : VDivR X.farm.param} {b : Badge S R.home}

lemma Apertured.pull {r} (h : X.Apertured d r) (ha : A.Armed) (g : X.Arrow Y) :
    Y.Apertured (g.transplant.fee d) r := by
  unfold Apertured
  have ok : g.transplant.OK := (ha.policy.transfer g.move).toOK
  rw [← ha.pull_hrz g, ok.cl, ← map_smul, ← map_sub]
  exact GD.weak_pull _ h

namespace Arrow
variable (g : X.Arrow Y)

lemma arborSp_iff (hb : b.Settled X.O.level) (p) :
    ptMap g.transplant.sp p ∈ X.arborSp b ↔ p ∈ Y.arborSp b := by
  change ptMap X.farm.special.base (ptMap g.special.map p) ∈ b.shade X.O.level ↔ _
  rw [← ptMap_comp, g.special.base, Special.low,ptMap_comp,← Set.mem_preimage,hb]
  rfl

variable {V : ValEnv R.k} {x : Y.M.space V.R}

lemma spill_eval (hx : Y.farm.param.val x ≠ 0) :
    VDivR.eval V x hx (g.transplant.fee d) =
      VDivR.eval V (g.map.map.app x) (g.farmMap.away.ne V hx) d :=
  VDivR.eval_pull ..

def washed (v : Y.farm.param.Touch) : X.farm.param.Touch where
  A := v.A
  x := g.map.map.app v.x
  hx := g.farmMap.away.ne v.A v.hx
  norm := by
    change v.A.val (v.A.ι (X.farm.param.val (g.farmMap.map.app v.x))) = 1
    rw [g.farmMap.param_eq, show g.farmMap.layer.e = 1 from g.unit, PNat.one_coe, pow_one]
    exact v.norm

lemma washed_arbor (ha : A.Armed) (hb : b.Settled X.O.level) (v : Y.farm.param.Touch) :
    (g.washed v).center ∈ X.arbor b ↔ v.center ∈ Y.arbor b := by
  have e : (g.washed v).center = ptMap g.farmMap.map v.center :=
    (ptMap_point ..).symm
  obtain ⟨p,hp⟩ := (ha.day_pump Y).exists_pt v
  rw [e,hp,← ptMap_comp,← g.farmMap.comm, ptMap_comp,mem_arbor_spIncl,mem_arbor_spIncl]
  exact g.arborSp_iff hb p

lemma spill_read [PlateauAPI R] {F} {C : Scene S F} {t} (act : A.Active C t)
    (y : C.Strings) (i) :
    Y.M.read Y.r t y i (g.transplant.fee d) = X.M.read X.r t y i d := by
  obtain ⟨z,rfl⟩ := Scene.strings_surjective y
  obtain ⟨x,arr⟩ := ((act.calibrated Y).unique z.pilot i).exists
  have arr' := arr.mono g.map g.reads
  rw [g.unit,PNat.one_coe,pow_one] at arr'
  have hx : Y.farm.param.val x ≠ 0 := arr.param.symm ▸ act.nonzero
  rw [act.read_unscaled z arr hx,
      act.read_unscaled z arr' (g.farmMap.away.ne F.naturalEnv hx)]
  exact g.spill_eval hx

variable {a : Axle A.D S} {i : A.D.Stone}

lemma spill_port (hx : ptMap Y.M.map (V.center x) = a.port Y.screen i) :
    ptMap X.M.map (V.center (g.map.map.app x)) = a.port X.screen i := by
  rw [ValEnv.center, ← ptMap_point, ← ptMap_comp, g.map.over, ptMap_comp]
  change ptMap _ (ptMap Y.M.map (V.center x)) = _
  rw [hx, Axle.port, Axle.spot, ← bpt_comp, Category.assoc, ofPoint_comp,
      Axle.port, Axle.spot, ← g.reads]
  rfl


end Arrow

lemma Drip.pull (h : X.Drip b d) (ha : A.Armed) (g : X.Arrow Y)
    (hb : b.Settled X.O.level) :
    Y.Drip b (g.transplant.fee d) where
  weak p hp := by
    have ok : g.transplant.OK := (ha.policy.transfer g.move).toOK
    rw [ok.cl,← map_neg]
    exact GD.weakAt_pull _ _ (h.weak _ ((g.arborSp_iff hb p).mpr hp))
  vanish v hv :=
    (g.spill_eval v.hx).trans (h.vanish (g.washed v) (by rwa [g.washed_arbor ha hb]))

lemma Pumped.pull [PlateauAPI R] {a : Axle A.D S} (h : X.Pumped a d)
    (ha : A.Armed) (g : X.Arrow Y) (hb : a.b.Settled X.O.level) :
    Y.Pumped a (g.transplant.fee d) := by
  have k := h.toDrip.pull ha g hb
  have ok : g.transplant.OK := (ha.policy.transfer g.move).toOK
  have he := ok.eff h.eff
  refine ⟨k, he, k.support ha he,
    fun _ _ hx _ p n => (g.spill_eval hx).trans (h.dry _ _ _ _ (g.spill_port p) n), ?_,
    fun act hw hc x i => (g.spill_read act x i).trans (h.read act hw hc x i)⟩
  intro V x hx i z p iw hz eq
  have t : X.farm.t.app (g.map.map.app x) = Y.farm.t.app x := by
    change X.farm.t.app (g.farmMap.map.app x) = _
    erw [g.farmMap.t, show g.farmMap.layer.e = 1 from g.unit,R.ram_one]
  refine (g.spill_eval hx).trans ((h.wet _ _ _ _ _ (g.spill_port p) iw hz ?_).trans
    (congrArg (a.poly V) (Subtype.ext (Prod.ext t rfl))))
  rw [← comp_app g.map.map,g.map.over,comp_app,g.map.layer.base,eq,S.forget_forget]

end Ordnance.Rig

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
