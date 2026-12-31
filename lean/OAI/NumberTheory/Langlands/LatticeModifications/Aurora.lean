module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Funds.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EntryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float

/-!
# Bare-to-paid ticket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Welcome

open _root_.CategoryTheory

variable {I D E ι κ : Type} [AddCommGroup D] [AddCommGroup E]
    {T : Type} [SmallCategory T] {M : Machine I} {R : M.Revision}
    {B : Playbill M D ι} {C : Playbill (M.revise R) E κ} {φ}

lemma faired
    (w : Welcome B C φ)
    {f : B.seeds.Map C.seeds} {a : Abacus M D T} {b : Abacus (M.revise R) E T}
    (s : Slider B C φ f a b)
    (hb : B.edict.Basic) (hc : C.edict.Basic)
    (k : a.Loaded B (.id _)) (l : b.Loaded C f) (r v : ℝ) :
    Roll.Faired B.reader.heart C.reader.heart (a.roll B) ((b.roll C).pre f) r v (r/v) := by
  simpa only [mul_one] using! Roll.Faired.along (x := r) (y := v) w.login.scales
    one_pos (w.slides s hb hc k l)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Welcome

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Probe Supply Emission Lab

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

variable [Serre.Available.{0}]

namespace Fueled

variable [OpenWater] [HarborCore]

variable (g : t.Fueled U F a m b s)
include g

lemma regular : (t.office F a m).Regular (m.station U F) (head F a) :=
  ⟨g.sent.laws.rules, HarborCore.reckon g.keystone.aboard.sail.anchor⟩

variable [Bare.Hand] [LoginLaw]

omit [LoginLaw] in
lemma dawn (c : Covered x U p) :
    Gantry.Dawn (m.station U F) (bareHead F) (head F a) (x.viewer m) (t.office F a m) := by
  have k := g.backed.choose_spec
  have hi (w : Qty) (h : F.White w) (b) :
      OrdLE (M := x.machine m) (m.station U F) w ((t.duo F a m).cut 0 b) ((t.duo F a m).cut 0 b) :=
    let z := k.lit.pledge.rates.zone (colorless_live h k.lit.pos)
    k.lit.pledge.rates.anti z z (show (0 : ℚ) ≤ 0 - 0 by simp) _
  refine ⟨?_,g.regular,rfl,c,?_,?_⟩
  · exact ⟨fun i => (k.age.lamp i).dark, fun i => (k.age.lamp i).factor,
      fun h => Bare.Hand.bounded k.age.dock h.swarm⟩
  · intro w h
    rw [← k.lit.pledge.flat.zero]
    exact hi w h false
  · intro w h
    erw [← k.lit.pledge.flat.low 0]
    exact hi w h true

lemma welcome (c : Covered x U p) :
    Nonempty (Welcome (R := (x.machine m).R) ((x.stage U).bill F m)
      (t.bill U F a m) 0) :=
  let o := t.office F a m
  ⟨{ src := fun _ _ _ => True
     tgt := (o.lease (m.station U F)).pass false
     login := ((LoginLaw.logins ..).dawn (g.dawn c)).some
     old := le_rfl
     new := le_rfl
     live := fun _ _ h => colorless_live h g.backed.choose_spec.lit.pos
     awake := Playbill.awake _ }⟩

end Fueled

variable {σ : Type} [Fintype σ]

omit [Serre.Available.{0}] in
lemma tag_colorless (L : Daylot σ) (v : σ → ℚ) :
    Atlas.tag (0 : Entry I ℚ) (dial (colorless ∘ L.ray)) v = Entry.net (L.width v) := by
  have e : dial (I := I) (colorless ∘ L.ray) = fun i => (L.ray i).path :=
    funext fun _ => pace_zero _
  rw [e, Atlas.tag_net]

lemma slider_colorless (setup : ((x.stage U).bill F m).Setup)
    {L : Daylot σ} (z : x.Floatwheel b m L) (c) :
    Slider (R := (x.machine m).R) ((x.stage U).bill F m) (t.bill U F a m) 0
      (t.entrance U F a m) ⟨c,z.ruler⟩ (paid (colorless ∘ L.ray) z c) := by
  refine ⟨?_,rfl,⟨fun _ => rfl, fun _ => .of_forall (fun _ _ _ _ => Car.Twin.refl _)⟩,?_⟩
  · exact Playbill.skid (C := t.bill U F a m) _ setup setup.grown.slated
      (relief.reindex 0 (fun _ _ => le_rfl)) (fun _ => rfl)
  intro l
  change Entry.relabel (0 : Idle →+ ℚ) (Atlas.tag _ (fun i => (L.ray i).path) _) =
    Atlas.tag _ (dial (colorless ∘ L.ray)) _
  rw [Atlas.tag_net, tag_colorless]
  rfl

section
variable {ι κ : Type} [Finite ι]
omit [Serre.Available.{0}] in
lemma route_push {r : Stencil σ ι} {t : Stencil σ κ}
    (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (r0 : r.origin = 0) (t0 : t.origin = 0)
    (e : ∀ i, t.dir i = f (r.dir i)) (z) :
    t.route z = (Route.ofRat f) (r.route z) := by
  have h : t.mat = f.comp r.mat := Euler.linearMap_ext fun i => by simp [e]
  rw [Stencil.route_apply, Stencil.route_apply, r0, t0, h]
  simpa using congrArg (fun p : Route σ κ => p z) (Route.ofRat_comp f r.mat)
end

omit [Serre.Available.{0}] in
lemma route_colorless (L : Daylot σ) (z) :
    (Fee.stencil F (colorless ∘ L.ray)).route z =
      railPath F ((L.stencil F).route z) :=
  route_push _ rfl rfl (fun _ => rfl) z

variable [OpenWater] [HarborCore] [Bare.Hand] [LoginLaw] [DayLaw] [Forge.DialLaw]

lemma Fueled.passport (g : t.Fueled U F a m b s) (c : Covered x U p) :
    Nonempty (t.Passport U F a m) := by
  let L := F.daylot s
  let k := g.backed.choose_spec
  let old := k.age.prod
  obtain ⟨z,rz,pz⟩ := k.fuse g.peer (L := L) (Face.daylot_ok (by exact le_rfl))
  let f := colorless ∘ L.ray
  let a₂ := paid f z (x.scenery.stamp m F)
  have v := rz.valid k.age k.age.atMark
  have w : a₂.Valid (t.bill U F a m) (Fee.stencil F f) 1 (t.entrance U F a m) :=
    have vp := pz.valid g.backed
    ⟨vp.toPlaced.pre (t.entrance U F a m),vp.calibrated⟩
  refine ⟨{
    σ := F
    d := L.degree
    s := L.stencil F
    t := Fee.stencil F f
    route := route_colorless L
    covers := Face.window_covers F
    a := _
    b := a₂
    x := 1
    y := 1
    src := v
    tgt := w
    high := v.high old.toStocked ?_
    faired := ?_ }⟩
  · change (F.window F).route.Enters _ _
    rw [Face.window_route,Face.route_self]
    exact Route.enters_id _
  · obtain ⟨q⟩ := g.welcome c
    have h := q.faired (slider_colorless old.toSetup z _) k.age.basic g.backed.basic
      (v.loaded old.toSetup) (w.loaded g.backed.setup) 1 1
    rw [div_one] at h
    exact h

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open PIT Lab

theorem service [OpenWater] [HarborCore] [Bare.Hand] [LoginLaw] [DayLaw]
    [Forge.DialLaw] [Forge.WheelLaw] [Forge.BurstLaw]
    [KeystoneLaw] [Upper.Theorem] [GridLaw] [SwitchgearAPI]
    [CanvasLaw] [CastLaw] [Test.RFLaw] [PackLaw] : Service where
  beats g :=
    have k := g.choose_spec.heated
    k.life k.passport

end OAI.NumberTheory.Langlands.LatticeModifications.XP
