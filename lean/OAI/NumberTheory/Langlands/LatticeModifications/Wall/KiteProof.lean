module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.AeroWing.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tether

/-!
# Contraction to the special actor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Eiger.AeroWing
open Crewed Space Filter Animator

variable {O O' : Layer S} {f : Fan S}
    {T : Trait S} {N : Precision S}
    {h : 0 < (O.level:ℕ∞)} {h' : 0 < (O'.level:ℕ∞)}
    {Y : (f.baseJob O).Lift} {Y' : (f.baseJob O').Lift}
    {D D' : Dial S}
variable {A B : R.Alg}

variable {P : Needle O h T f}

namespace Push

variable (p : Push h P.lift D)

/-- Specialization agrees with the actor action. -/
def Collapses : Prop :=
  ∀ {A} (w : wind h P.lift D A),
    P.Tracks w.x.1 (p.map.app w) w.u.a

lemma test [DeltaAPI R.toGround] [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] (c : p.Collapses)
    (hy : P.lift.Noble) :
    P.farm.Test ((probe h P.lift D).link p.map) := by
  have fine := (fine h P.lift D hy).link p.over
  refine ⟨fine, fine.tended hy.toClean ((buoyant h _ D).floats hy.charted).isOpenMap, ?_⟩
  intro W _ u x e
  have e' {A} (z : W A) : (u.app z).x.1 = (x.app z).1 :=
    congrArg (fun m => m.app z) e.symm
  have g {A} (z : W A) :
      ∃ ha : (u.app z).u.a.Fits 0,
      (P.sil.spAct.act _ (x.app z) ha).1 = p.map.app (u.app z) := by
    obtain ⟨ha, eh⟩ := c (u.app z) (by rw [e']; exact (x.app z).2)
    refine ⟨ha, ?_⟩
    exact (congrArg (fun y => (P.sil.spAct.act _ y ha).1)
      (Subtype.ext (e' z).symm)).trans eh
  let a : W ⟶ P.farm.special.gd.arr :=
    { app := fun z => ⟨x.app z, (u.app z).u.a, (g z).choose⟩
      naturality := fun φ z => Reframe.Arrow.ext (x.naturality φ z)
        (congrArg (fun w => w.u.a) (u.naturality φ z)) }
  exact ⟨a, rfl, Space.hom_ext (fun _ z => (g z).choose_spec)⟩

end Push

/-- Two contracted parameters with the same special source and actor agree. -/
lemma sink_same {D₁ D₂ D : Dial S}
    (a : D₁.Closer D) (b : D₂.Closer D)
    (w : wind h Y D₁ A) (v : wind h Y D₂ A)
    (t : tval w = 0)
    (ex : w.x.1 = v.x.1)
    (ea : w.u.a = v.u.a) :
    (sink a).app w = (sink b).app v := by
  have t' : tval v = 0 := (congrArg Y.job.t.app ex.symm).trans t
  refine Current.Arrow.ext (Prod.ext ex ?_) ?_
  · change a.tune (tval w) _ = b.tune (tval v) _
    rw [t, t', a.tune_zero, b.tune_zero]
  · change a.tweak (tval w) _ = b.tweak (tval v) _
    rw [t, t', a.tweak_zero, b.tweak_zero, ea]

/-- Flagship data: a storm at the cap and a reference loose precision lift. -/
structure Flag (P : Needle O h T f) (N : Precision S) extends Storm P N where
  layer : O.Valid
  noble : P.lift.Noble
  m : ℕ
  loose : Push h P.lift (.soft T N f m)

namespace Flag

variable [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [LiftAPI R.toGround] [TerrainAPI S] [VistaAPI S]
variable (s : Flag P N)

include s in
lemma uniq (p q : Push h P.lift D) : p = q :=
  p.uniq q (f.base_clean s.layer) s.noble

lemma collapses (p : Push h P.lift D) (a : D.Closer (.soft T N f s.m)) :
    p.Collapses := by
  intro A w t
  have fit : D.Fit h (tval w) w.x.2 w.u := w.fit
  have t' : tval w = 0 := t
  rw [t', Dial.fit_at_zero] at fit
  refine ⟨fit, ?_⟩
  let u := (f.air T h).cast _ fit
  let v := (zeroErr T N h P.lift).app ⟨(u, w.x.1), t.symm⟩
  refine (s.act u w.x.1 t.symm).symm.trans ?_
  change s.push.map.app v = _
  rw [s.uniq s.push (s.loose.restrict (Dial.shy ..)), s.uniq p (s.loose.restrict a)]
  exact congrArg s.loose.map.app (sink_same a (Dial.shy ..) w v t' rfl rfl).symm

lemma cap : s.push.Collapses :=
  s.collapses _ (Dial.shy ..)

include s

lemma cooled : P.sil.Cooled := by
  intro A a x e
  have c := s.cap ((zeroErr T N h P.lift).app ⟨(a, x.1), e⟩) x.2
  obtain ⟨f, eh⟩ := c
  exact ⟨f, eh.trans (s.act ..)⟩

lemma climate : P.farm.Climate :=
  P.sil.climate s.cooled s.noble.toClean s.layer

lemma tested [DeltaAPI R.toGround] : (kit T N f).Tested P := by
  filter_upwards [eventually_gt_atTop s.m] with n hn Q hQ
  rw [mem_probes] at hQ
  subst Q
  intro d e _
  obtain ⟨a⟩ := Dial.closer T N f hn
  exact Push.test ⟨d, e⟩ (s.collapses _ a) s.noble

end Flag

lemma flagged [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [LiftAPI R.toGround] [TerrainAPI S] [VistaAPI S]
    (v : O.Valid) (t : ((kit T N f) O h).Aloft Y) :
    ∃ P : Needle O h T f, P.lift = Y ∧ P.Spun ∧ Nonempty (Flag P N) := by
  obtain ⟨m, hm⟩ := t.lifts.exists
  have nl : Nonempty (Push h Y (.soft T N f m)) :=
    (hm _ ((mem_probes ..).mpr rfl)).elim fun p e => ⟨p, e⟩
  obtain ⟨loose⟩ := nl
  obtain ⟨P, rfl, hs, ⟨s⟩⟩ := (loose.restrict (Dial.shy ..)).spun
    (f.base_clean v) t.toNoble
  exact ⟨P, rfl, hs, ⟨s, v, t.toNoble, m, loose⟩⟩

end Eiger.AeroWing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Shake exactness for the animator probes
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Eiger.AeroWing
open Crewed Space Filter Animator

variable {O O' : Layer S} {f : Fan S}
    {T : Trait S} {N : Precision S}
    {h : 0 < (O.level:ℕ∞)} {h' : 0 < (O'.level:ℕ∞)}
    {Y : (f.baseJob O).Lift} {Y' : (f.baseJob O').Lift}
    {D D' : Dial S}
variable {A B : R.Alg}

variable {P : Needle O h T f}

namespace Flag

variable (s : Flag P N)
variable [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    [LiftAPI R.toGround] [TerrainAPI S] [VistaAPI S]
    [DeltaAPI R.toGround] [LinkAPI R.toGround] [ClimateAPI S]



def shake : P.Shake N where
  lift x e a h := s.push.map.app ⟨(x, e), a, h⟩
  natural φ _ _ _ _ := (s.push.map.naturality φ _).symm
  over x e a h := congrArg Prod.fst (s.push.over_app _)
  special x e a h := s.cap ⟨(x, e), a, h⟩
  same _ x e a h := s.climate.agree_eval (s.push.test s.cap s.noble) _ ⟨(x, e), a, h⟩
  aero x e a h := by
    intro z hz
    rw [Fan.whip_driver (show a.Okay _ _ _ from h)]
    have t : P.dir.app (s.push.map.app ⟨(x, e), a, h⟩) =
        f.turn (Animator.driver h) (P.dir.app x) :=
      congrArg Prod.snd (s.push.over_app _)
    rw [t]
    exact hz.turn _

lemma turns : s.shake.Turns := by
  intro A z
  exact (congrArg Prod.snd (s.push.over_app ⟨(z.x, z.e), z.a, z.visit⟩)).symm

private abbrev gustMap (P : Needle O h T f) (N : Precision S) :
    P.rock N ⟶ wind h P.lift (.cap T N f) :=
  (P.rockIso N).hom

lemma carry_aux (L : VLine P.farm.param) (r : L.Sec) (hr : L.Extends r)
    (p : Push h P.lift D) (c : p.Collapses) (a : (Dial.cap T N f).Closer D) :
    s.shake.Carries L.line r := by
  let i : P.farm.gd.arr ⟶ wind h P.lift D := zeroErr T N h P.lift ≫ sink a
  let j := gustMap P N ≫ sink a
  have he : s.push = p.restrict a := s.uniq ..
  have ha {A} (z : P.farm.gd.arr A) : P.farm.gd.Edge z
      ((i.app z).x.1) (p.map.app (i.app z)) := by
    refine ⟨rfl, ?_⟩
    have b := s.act z.1.1 z.1.2 z.2
    rw [he] at b
    exact b.symm
  have hd : s.shake.dest = j ≫ p.map := by
    change gustMap P N ≫ s.push.map = _
    rw [he]; rfl
  obtain ⟨u, hu, hz⟩ := s.climate.carry (p.test c s.noble) L r hr

  suffices ∀ d : P.rock N ⟶ P.space, d = j ≫ p.map →
      ∃ v : (QC.pull (P.root N)).obj L.line.sheaf.val ≅ (QC.pull d).obj L.line.sheaf.val,
      (∀ {A} (w : P.rock N A),
        v.hom.app w (r.eval w.x) = r.eval (d.app w)) ∧
      ∀ {A} (w : P.rock N A) h (e : P.farm.gd.Edge (Needle.twig w h) w.x (d.app w)),
        v.hom.app w = L.line.sheaf.act e by
    obtain ⟨v, hv, hve⟩ := this _ hd
    exact ⟨v, @hv, fun w h x => congrFun (hve w h _) x⟩
  rintro _ rfl
  refine ⟨(QC.pull j).mapIso u, fun w => hu _, ?_⟩
  intro A w t e
  have hw : j.app w = i.app (Needle.twig w t) :=
    sink_same a a ((gustMap P N).app w)
      ((zeroErr T N h P.lift).app (Needle.twig w t)) t rfl rfl
  have aux (z : P.farm.gd.arr A) (x : wind h P.lift D A) (eq : x = i.app z)
      (e : P.farm.gd.Edge z x.x.1 (p.map.app x)) :
      u.hom.app x = L.line.sheaf.act e := by
    subst x
    exact hz i ha z
  exact aux _ _ hw e

include s in
lemma resilient (hP : P.Spun) : P.Resilient N where
  shake := by
    refine ⟨s.shake, Needle.Shake.Turns.boundary s.turns hP, ?_⟩
    intro L z hz
    let a := Dial.lessen T N f s.m
    exact s.carry_aux L z hz (s.loose.restrict a) (s.collapses _ a) (Dial.shy ..)

end Flag
end Eiger.AeroWing

open Eiger.AeroWing Crewed

lemma aeroKitAPI [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    [LiftAPI R.toGround] [TerrainAPI S] [VistaAPI S]
    [DeltaAPI R.toGround] [LinkAPI R.toGround] [ClimateAPI S] :
    AeroKitAPI S where
  kit T N f := by
    refine ⟨kit T N f, works .., ?_⟩
    intro O h v Y t
    obtain ⟨P, rfl, hP, ⟨s⟩⟩ := flagged v t
    exact ⟨P, rfl, hP, s.cooled, s.resilient hP, s.tested⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
