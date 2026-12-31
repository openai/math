module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerSpire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerDial

/-!
# The animator probe: construction, geometry and compatibility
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

section
variable (h Y D)

def current : Current S O.level (Y.space ×ₛ S.inputs) where
  pos := h
  q :=
    { app := fun x => D.tag (Y.job.t.app x.1) x.2
      naturality := by intro _ _ φ x; erw [D.tag_map, ← Y.job.t.naturality]; rfl }
  d :=
    { app := fun x => D.mist (Y.job.t.app x.1)
      naturality := by intro _ _ φ x; erw [D.mist_map, ← Y.job.t.naturality]; rfl }
  dvd _ := D.dvd _ _

abbrev wind := (current h Y D).arr

end

variable (w : wind h Y D A)

abbrev zval : O.space A := (Y.map.app w.x.1).1
abbrev yval : f.land A := (Y.map.app w.x.1).2
abbrev tval : R.Coord A := Y.job.t.app w.x.1

def landAt : f.land A :=
  f.turn ((current h Y D).steer w) (yval w)

def layerAt : O.space A :=
  O.lift (D.tag (tval w) w.x.2) w.u.a (zval w) w.fit.1 (D.allowed _ _)

lemma layerAt_map (φ : A ⟶ B) :
    layerAt ((wind h Y D).map φ w) = O.space.map φ (layerAt w) :=
  (O.lift_congr ((current h Y D).q.naturality φ w.x) rfl
    (congrArg Prod.fst (Y.map.naturality φ w.x.1))).trans (O.map_lift ..).symm

lemma landAt_map (φ : A ⟶ B) :
    landAt ((wind h Y D).map φ w) = f.land.map φ (landAt w) := by
  rw [landAt, landAt, f.map_turn, Current.steer_map]
  exact congrArg _ (congrArg Prod.snd (Y.map.naturality φ w.x.1))

section
variable (h Y D)

abbrev probe : Probe Y where
  space := wind h Y D
  src := (current h Y D).src ≫ prod.fst
  dst :=
    { app := fun w => (layerAt w, landAt w)
      naturality := fun φ w => Prod.ext (layerAt_map w φ) (landAt_map w φ) }

end

variable (a : D.Closer D')

def sink : wind h Y D ⟶ wind h Y D' where
  app w := ⟨(w.x.1, a.tune (tval w) w.x.2), a.tweak (tval w) w.u, a.fit w.fit⟩
  naturality φ w := by
    refine Current.Arrow.ext (Prod.ext rfl ?_) ?_
    · change _ = S.inputs.map _ (a.tune (Y.job.t.app _) _)
      erw [a.tune_map, ← Y.job.t.naturality]; rfl
    · change _ = Animator.map _ (a.tweak (Y.job.t.app _) _)
      erw [a.tweak_map, ← Y.job.t.naturality]; rfl

lemma sink_dst : sink a ≫ (probe h Y D').dst = (probe h Y D).dst := by
  refine Space.hom_ext (fun A w => Prod.ext ?_ ?_)
  · exact O.lift_congr (a.tag_eq ..) rfl rfl
  · exact congrArg (fun s => f.turn s (yval w)) (a.driver_eq w.fit)

include a in
lemma lifts (g : (probe h Y D').Lifts) : (probe h Y D).Lifts := by
  obtain ⟨e, he⟩ := g
  exact ⟨sink a ≫ e, by rw [Category.assoc, he, sink_dst]⟩

section
variable (h h') (i : O.Map O') (hi : i.e = 1)
    {g : Y.space ⟶ Y'.space} (e : g ≫ Y'.map = Y.map ≫ f.changeLayer i)

include e in
lemma sweep_cohere (x : Y.space A) :
    Y'.map.app (g.app x) =
      (i.map.app (Y.map.app x).1, (Y.map.app x).2) :=
  congrArg (fun m => m.app x) e

include hi e in
lemma sweep_t (x : Y.space A) :
    Y'.job.t.app (g.app x) = Y.job.t.app x := by
  change O'.t.app (Y'.map.app (g.app x)).1 = _
  erw [sweep_cohere i e, i.t, hi, R.ram_one]
  rfl

def sweep : wind h Y D ⟶ wind h' Y' D where
  app w :=
    ⟨(g.app w.x.1, w.x.2), w.u.descend i.le, by
      change D.Fit h' (Y'.job.t.app (g.app w.x.1)) w.x.2 _
      rw [sweep_t i hi e]
      exact w.fit.descend i.le h'⟩
  naturality φ w :=
    Current.Arrow.ext (Prod.ext (g.naturality ..) rfl) (descend_map ..)

lemma sweep_dst :
    sweep h h' i hi e ≫ (probe h' Y' D).dst =
      (probe h Y D).dst ≫ f.changeLayer i := by
  refine Space.hom_ext (fun A w => ?_)
  let w' := (sweep h h' i hi e).app w
  have b := sweep_cohere i e w.x.1
  have c : tval w' = tval w := sweep_t i hi e _
  refine Prod.ext ?_ ?_
  · change layerAt w' = i.map.app (layerAt w)
    unfold layerAt
    erw [i.lift]
    exact O'.lift_congr (congrArg (fun t => D.tag t w.x.2) c) rfl (congrArg Prod.fst b)
  · change landAt w' = landAt w
    unfold landAt
    have v : (current h' Y' D).steer w' = (current h Y D).steer w :=
      (driver_congr rfl (congrArg D.mist c)).trans (descend_driver i.le h' w.fit)
    rw [v]
    exact congrArg _ (congrArg Prod.snd b)

end

section
variable [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    (h Y D)

lemma buoyant : Buoyant (probe h Y D).src :=
  (current h Y D).buoyant.comp (S.inputs_buoyant.prod_fst _)

lemma fine (hy : Y.Noble) : (probe h Y D).Fine :=
  let q := (buoyant h Y D).floats hy.charted
  let z : Y.job.Lift := ⟨_, (probe h Y D).src⟩
  { charted := q.charted
    normal := q.normal hy.normal
    dense := show Dense z.job.nz from z.nz.symm ▸ hy.dense.preimage q.isOpenMap
    t := Space.hom_ext (fun _ _ => O.t_lift ..) }

end

def kit (T : Trait S) (N : Precision S) (f : Fan S) : f.Kit :=
  fun _ h => ⟨fun Y m => [probe h Y (.soft T N f m)]⟩

variable (T N f h h')

lemma mem_probes (Y : (f.baseJob O).Lift) (m : ℕ) (Q) :
    Q ∈ (kit T N f O h).probes Y m ↔ Q = probe h Y (.soft T N f m) :=
  List.mem_singleton

lemma sim (i : O.Map O') (hi : i.e = 1) :
    (kit T N f O h).Sim (kit T N f O' h') (f.changeLayer i) := by
  intro Y' _
  filter_upwards with m Y _ g e
  filter_upwards [eventually_gt_atTop m] with n hmn Q hQ
  rw [mem_probes] at hQ
  subst Q
  obtain ⟨c⟩ := Dial.closer T N f hmn
  refine Or.inl ⟨_, (mem_probes ..).mpr rfl, sink c ≫ sweep h h' i hi e, rfl, ?_⟩
  rw [Category.assoc, sweep_dst, ← Category.assoc, sink_dst]

lemma lifts_portal {M : Model O T} {m : ℕ} (s : M.Slack N m) :
    (probe h (f.portal M) (.soft T N f m)).Lifts := by
  let g : wind h (f.portal M) (.soft T N f m) ⟶ (f.portal M).space :=
    { app := fun w => (s.lift w.x.1.1 w.x.2 w.u.a w.fit.1, landAt w)
      naturality := fun φ w => Prod.ext (s.natural ..).symm (landAt_map w φ) }
  exact ⟨g, Space.hom_ext (fun _ _ => Prod.ext (s.over ..) rfl)⟩

lemma works [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    [TerrainAPI S] [VistaAPI S] : (kit T N f).Works T N where
  ready {O h} v :=
    { toClean := f.base_clean v
      fine := by
        intro Y hy
        filter_upwards with m Q hQ
        rw [mem_probes] at hQ
        subst Q
        exact fine _ _ _ hy
      sim := sim _ _ _ _ _ (.refl _) rfl }
  sim _ _ i hi := sim _ _ _ _ _ i hi
  portal M _ z y := by
    obtain ⟨m,⟨s⟩⟩ := z
    refine ⟨y, ?_⟩
    filter_upwards [eventually_gt_atTop m] with n hmn Q hQ
    rw [mem_probes] at hQ
    subst Q
    obtain ⟨c⟩ := Dial.closer T N f hmn
    exact lifts c (lifts_portal _ _ _ _ s)

end Eiger.AeroWing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Silo action from lifted winds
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

/-- Uniqueness along buoyant extensions. -/
lemma unique [LiftAPI R.toGround] {X : Job R.toGround} {Y : X.Lift}
    (hx : X.Clean) (hy : Y.Noble) {W : Space R.k} {p : W ⟶ Y.space} (hp : Buoyant p)
    {a b : W ⟶ Y.space} (ha : a ≫ Y.job.t = p ≫ Y.job.t)
    (e : a ≫ Y.map = b ≫ Y.map) : a = b := by
  let Z : Y.job.Lift := ⟨_, p⟩
  have q := hp.floats hy.charted
  have hz : Z.job.Clean := ⟨q.charted, q.normal hy.normal,
    Z.nz.symm ▸ hy.dense.preimage q.isOpenMap⟩
  exact hy.unique hx hz (Z.job.away_of_t X _ ((Category.assoc ..).trans ha)) rfl e.symm

structure Push (h : 0 < (O.level:ℕ∞)) (Y : (f.baseJob O).Lift) (D : Dial S) where
  map : wind h Y D ⟶ Y.space
  over : map ≫ Y.map = (probe h Y D).dst

namespace Push

variable (p : Push h Y D)

lemma over_app (w : wind h Y D A) :
    Y.map.app (p.map.app w) = (layerAt w, landAt w) :=
  congrArg (fun m => m.app w) p.over

lemma t (w : wind h Y D A) :
    Y.job.t.app (p.map.app w) = tval w := by
  change O.t.app (Y.map.app _).1 = _
  rw [p.over_app]
  exact O.t_lift ..

def restrict (p : Push h Y D') (a : D.Closer D') : Push h Y D where
  map := sink a ≫ p.map
  over := by rw [Category.assoc, p.over, sink_dst]

lemma uniq [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [LiftAPI R.toGround] (q : Push h Y D)
    (hx : (f.baseJob O).Clean) (hy : Y.Noble) :
    p = q := by
  have eq := unique hx hy (buoyant h Y D) (Space.hom_ext fun _ w => p.t w)
    (p.over.trans q.over.symm)
  cases p; cases q; cases eq; rfl

end Push

section
variable (h Y T N)

abbrev vane := pb (f.air T h).src Y.job.t

def zeroErr : vane T h Y ⟶ wind h Y (.cap T N f) where
  app v :=
    ⟨(v.1.2, 0), v.1.1.u, by
      change v.1.1.u.Okay h (f.gnat (Y.job.t.app _)) (T.adjust N _ 0)
      erw [← v.2, T.adjust_zero]
      exact v.1.1.fit⟩
  naturality φ _ :=
    Current.Arrow.ext (Prod.ext rfl (funext fun _ => (map_zero (core.map R.p φ).hom).symm)) rfl

end

namespace Push

variable (p : Push h Y (.cap T N f))

/-- Zero-error action. -/
def blow : vane T h Y ⟶ Y.space := zeroErr T N h Y ≫ p.map

abbrev act (a : (f.air T h).arr A) (y : Y.space A) (e : a.x = Y.job.t.app y) : Y.space A :=
  p.blow.app ⟨(a, y), e⟩

lemma act_t (a : (f.air T h).arr A) (y : Y.space A) (e) :
    Y.job.t.app (p.act a y e) = a.x :=
  (p.t _).trans e.symm

variable (a : (f.air T h).arr A) (y : Y.space A) (e : a.x = Y.job.t.app y)

set_option backward.isDefEq.respectTransparency.types false in
lemma act_layer :
    (Y.map.app (p.act a y e)).1 =
      O.lift _ a.u.a (Y.map.app y).1 a.fit.1
        (by change Allowed (Y.job.t.app y) _; rw [← e]; exact (f.air T h).allowed _) := by
  rw [act, blow, comp_app, p.over_app]
  refine O.lift_congr ?_ rfl rfl
  change T.adjust _ (Y.job.t.app y) 0 = _
  rw [T.adjust_zero, ← e]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma act_dir :
    (Y.map.app (p.act a y e)).2 = f.turn ((f.air T h).steer a) (Y.map.app y).2 := by
  rw [act, blow, comp_app, p.over_app]
  exact congrArg (fun d => f.turn d (Y.map.app y).2)
    (driver_congr rfl (congrArg f.gnat e.symm))

lemma map_act_id (t : R.line A) (e : t = Y.job.t.app y) :
    Y.map.app (p.act ((f.air T h).id.app t) y e) = Y.map.app y := by
  refine Prod.ext ((p.act_layer ..).trans (O.lift_one ..)) ?_
  erw [p.act_dir, Current.steer_id, Fan.one_turn]

lemma map_act_comp (b : (f.air T h).arr A) (ab : a.x = b.x)
    (ee : b.x = Y.job.t.app (p.act a y e)) :
    Y.map.app (p.act ((f.air T h).comp a b ab) y e) =
      Y.map.app (p.act b (p.act a y e) ee) := by
  have hb : b.u.a.Fits ((f.air T h).q.app a.x) := by rw [ab]; exact b.fit.1
  refine Prod.ext ?_ ?_
  · erw [act_layer, act_layer]
    have H := O.lift_mul _ _ _ (Y.map.app y).1 hb a.fit.1
      (by change Allowed (Y.job.t.app y) _; rw [← e]; exact (f.air T h).allowed _)
    exact (O.lift_congr rfl ((f.air T h).mul a b ab).a rfl).trans
      (H.trans (O.lift_congr (congrArg _ ab) rfl (p.act_layer a y e).symm))
  · erw [act_dir, act_dir, act_dir, Current.steer_comp, f.mul_turn]

variable [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [LiftAPI R.toGround]
    (hx : (f.baseJob O).Clean) (hy : Y.Noble)

include hx hy

omit [LandAPI S] [FloatAPI R.toGround] in
lemma act_id (t : R.line A) (e : t = Y.job.t.app y) :
    p.act ((f.air T h).id.app t) y e = y := by
  let g : Y.space ⟶ vane T h Y :=
    pb.lift (Y.job.t ≫ (f.air T h).id) (𝟙 _) rfl
  have E : 𝟙 Y.space = g ≫ p.blow :=
    unique hx hy (Buoyant.of_isIso (𝟙 _)) rfl
      (Space.hom_ext (fun _ y => (p.map_act_id y _ rfl).symm))
  subst t
  exact congrArg (fun m => m.app y) E.symm

lemma act_comp (b : (f.air T h).arr A) (ab : a.x = b.x)
    (ee : b.x = Y.job.t.app (p.act a y e)) :
    p.act ((f.air T h).comp a b ab) y e = p.act b (p.act a y e) ee := by
  let C := f.air T h
  let z : vane T h Y ⟶ R.line := pb.fst .. ≫ C.src
  let B := pb C.src z
  let L : B ⟶ vane T h Y :=
    { app := fun v =>
        ⟨(C.comp v.1.2.1.1 v.1.1 v.2.symm, v.1.2.1.2), v.1.2.2⟩
      naturality := fun _ _ => Subtype.ext (Prod.ext (C.gd.map_comp ..).symm rfl) }
  let R : B ⟶ vane T h Y := pb.lift (pb.fst ..) (pb.snd .. ≫ p.blow)
    (Space.hom_ext fun _ v => v.2.trans (p.act_t ..).symm)
  have b1 := C.toCurrent.buoyant.base (pb.isPullback _ z)
  have b2 := C.toCurrent.buoyant.base (pb.isPullback _ Y.job.t)
  have H : L ≫ p.blow = R ≫ p.blow := by
    apply unique hx hy (b1.comp b2)
    · exact Space.hom_ext fun _ v => (p.act_t ..).trans v.1.2.2
    · exact Space.hom_ext fun _ v => p.map_act_comp ..
  exact congrArg (fun m => m.app ⟨(b, ⟨(a, y), e⟩), ab.symm⟩) H


def silo : Silo O (f.air T h) where
  space := Y.space
  map := Y.map ≫ prod.fst
  wind :=
    { act := p.act
      app_act := p.act_t
      act_map := fun φ a x e => p.blow.naturality φ ⟨(a, x), e⟩
      act_id := fun t y => p.act_id y hx hy t
      act_comp := fun a b y ab e => p.act_comp a y e hx hy b ab _ }
  over := p.act_layer

lemma aligned : (p.silo hx hy).Aligned (Y.map ≫ prod.snd) :=
  fun a y e => (p.act_dir a y e).symm

end Push

/-- Push at cap, agreeing with the needle's action. -/
structure Storm (P : Needle O h T f) (N : Precision S) where
  push : Push h P.lift (.cap T N f)
  act {A : R.Alg} (a : (f.air T h).arr A) y e : push.act a y e = P.sil.wind.act a y e

theorem Push.spun [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [LiftAPI R.toGround]
    (p : Push h Y (.cap T N f)) (hx : (f.baseJob O).Clean) (hy : Y.Noble) :
    ∃ P : Needle O h T f, P.lift = Y ∧ P.Spun ∧ Nonempty (Storm P N) :=
  ⟨Silo.Aligned.needle (p.aligned hx hy), rfl, Needle.spun_needle _, ⟨p, fun _ _ _ => rfl⟩⟩

end Eiger.AeroWing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
