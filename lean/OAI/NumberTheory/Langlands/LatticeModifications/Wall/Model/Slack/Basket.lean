module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Corral
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir

/-!
# The ordinary spar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Crewed

namespace Model.Slack

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {M : Model O T} {N : Precision S} {m : ℕ} {A : R.Alg}

local notation "sw" n => Crewed.sway T N M.jobLift n
local notation "orig" n => Probe.src (vane T N M.jobLift n)

lemma ripple_zero {w : (sw m) A} {x : M.special.space A}
    (e : (orig m).app w = M.spIncl.app x) :
    M.flexBase.app w.src.1 = (0 : R.Coord A) := by
  change M.flexBase.app ((orig m).app w) = _
  rw [e]
  exact (congrArg O.t.app (congrArg (·.app x) M.deck.cart.w)).trans
    (M.special.map.app x).property

lemma fits {w : (sw m) A} {x : M.special.space A}
    (e : (orig m).app w = M.spIncl.app x) :
    w.actor.Fits (M.special.input.app x) := by
  have r : w.actor.Fits (T.nudge N m (M.flexBase.app w.src.1) w.src.2) := w.fits
  rw [ripple_zero e,T.nudge_at_zero] at r
  exact r

variable (s : M.Slack N m)

section
variable [LandAPI S] (ok : M.Valid)

def basket : M.deck.Spar where
  space := sw m
  src := orig m
  tgt := s.drift
  charted := ok.sway ..
  actor w := w.actor
  natural _ _ := rfl
  time := by
    change s.drift ≫ M.map ≫ O.t = _
    rw [← Category.assoc,s.drift_map]
    exact vane_t ..
  arr := {
    app w := ⟨w.val.2,w.val.1.actor,fits w.property⟩
    naturality _ _ := rfl }
  arr_src := rfl
  special _ := rfl
  arr_tgt := hom_ext (by
    rintro A ⟨⟨w,x⟩,e⟩
    exact (M.equivariant_spIncl.act _ _ (fits e)).trans
      ((M.act.act_congr rfl e.symm).trans
        (s.specialize _ _ _ w.fits (ripple_zero e)).symm))

set_option backward.isDefEq.respectTransparency.types false in
lemma wide : (s.basket ok).Wide s.toFlex :=
  fun x e a h => ⟨⟨(x,attenuate (R.margin m (M.flexBase.app x)) e),a,by
    change a.Fits (T.nudge N m (M.flexBase.app x) (attenuate _ e))
    rwa [T.nudge_margin]⟩,rfl,rfl,rfl⟩

end

variable [AirAPI S] (ok : M.Nice)
variable [ClimateAPI S] [LinkAPI R.toGround] (L : VLine M.param)
include ok

private lemma carried :
    ∃ c : (QC.pull (orig m)).obj L.line.sheaf.val ≅
      (QC.pull s.drift).obj L.line.sheaf.val,
      ∀ {A} (w : (sw m) A) hx hy, c.hom.app w (L.frame _ hx).vec = (L.frame _ hy).vec := by
  have e := (ok.climate.joint (ok.test s)).agree ok.climate.toClean (VDiv.bare L.div)
  obtain ⟨i,b⟩ := (VLine.div_eq_iff ..).mp e
  refine ⟨(EQC.forget _).mapIso i, fun w h _ => b w h⟩

variable [ChartedAPI R.k]
omit [LinkAPI R.toGround] in
private lemma pebble
    (q : M.gd.arr ⟶ sw m)
    (edge : ∀ {A} (a : M.gd.arr A), M.gd.Edge a ((orig m).app (q.app a)) (s.drift.app (q.app a)))
    (c : (QC.pull (orig m)).obj L.line.sheaf.val ⟶ (QC.pull s.drift).obj L.line.sheaf.val)
    (b : ∀ {A} (w : (sw m) A) hx hy, c.app w (L.frame _ hx).vec = (L.frame _ hy).vec) :
    ∀ {A} (w : (sw m) A) (a : M.gd.arr A), q.app a = w →
      ∀ h : M.gd.Edge a ((orig m).app w) (s.drift.app w),
        ∀ v, c.app w v = L.line.sheaf.act h v := by
  let P := L.line.val.pull (q ≫ orig m)
  let Q := L.line.val.pull (q ≫ s.drift)
  let g : P.sheaf ⟶ Q.sheaf := {
    app a := L.line.sheaf.act (edge a)
    app_add a := map_add _
    app_smul a := map_smul _
    naturality := by
      intro A B a a' f e v
      symm
      exact L.line.sheaf.map_act f _ _ _ _ e v
  }
  have eq : (QC.pull q).map c = g := by
    have j := ok.climate.arrow.toClean
    refine hom_ext_dense (L := P) (N := Q) M.farm.arrow.job.param.sec j.charted.reduced j.dense ?_
    intro A a u v
    have ux : IsUnit (M.param.val ((orig m).app (q.app a))) := by
      rw [← (edge a).1]
      exact u
    have uy : IsUnit (M.param.val (s.drift.app (q.app a))) := by
      rw [← M.param.inv (edge a)]
      exact ux
    let e : P.Frame a := (L.frame _ ux).pull (q ≫ orig m)
    erw [← e.coeff_smul_vec v, QC.Hom.app_smul, QC.Hom.app_smul]
    exact congrArg (_ • ·) ((b _ ux uy).trans (L.act (edge a) ux uy).symm)
  rintro _ _ a rfl h v
  exact congrArg (fun f : P.sheaf ⟶ Q.sheaf => f.app a v) eq

lemma padded [LandAPI S] :
    let J := s.step.basket ok.toValid
    ∃ c : (QC.pull J.src).obj L.line.sheaf.val ≅ (QC.pull J.tgt).obj L.line.sheaf.val,
      (∀ {A} (w : J.space A) hx hy, c.hom.app w (L.frame _ hx).vec = (L.frame _ hy).vec) ∧
      ∀ {A} (w : J.space A) (x : M.special.space A) (hx : J.src.app w = M.spIncl.app x)
        (e : M.gd.Edge (M.gdSp.arr.app (J.arr.app ⟨(w,x),hx⟩)) (J.src.app w) (J.tgt.app w))
        (v), c.hom.app w v = L.line.sheaf.act e v := by
  let r := sink T N M.jobLift m
  obtain ⟨c,b⟩ := s.carried ok L
  intro J
  refine ⟨(QC.pull r).mapIso c,fun w => b (r.app w), ?_⟩
  intro A w x hx e v
  let a := M.gdSp.arr.app (J.arr.app ⟨(w,x),hx⟩)
  let q := M.quiet N m
  have drift := ok.toValid.crisp.quiet_drift s
  refine s.pebble ok L q (fun b => ⟨rfl, congrArg (·.app b) drift.symm⟩) c.hom b (r.app w) a ?_ e v
  refine Reframe.Arrow.ext (Prod.ext e.1 ?_) (Actor.lower_refl _)
  let w' : (sw (m+1)) A := w
  change (q.app a).src.2 =
    attenuate (R.loss m (M.flexBase.app w'.src.1)) w'.src.2
  rw [ripple_zero (w := w') hx, Ground.loss_zero,zero_attenuate]
  rfl

end Model.Slack
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
