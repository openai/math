module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Dusk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Mono
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Courier
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-! # Narrow illumination -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {b : U.Branch V} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {σ : Type} [Finite σ]

namespace XP.Torches

variable {c : Calendar x b y}
  {t : Narrow x} {u : Narrow y} {f : σ → Fee}

namespace Backed

variable (g : t.Backed U F a m p s)
include g

omit [Serre.Available] in
lemma dark (c : ℚ) : (t.duo F a m).lo c = ⊥ := by
  rw [g.choose_spec.lit.pledge.flat.low c]
  funext i A
  change (((x i).lamp.τ).app _).push ⊤ = ⊥
  rw [(g.choose_spec.age.lamp i).dark, Mor.zero_push]

omit [Serre.Available] in
lemma clear [Bare.Hand] :
    (x.viewer m).Unshaded (m.station U F) (head F a) :=
  let k := g.choose_spec.age
  ⟨fun i => (k.lamp i).dark, fun i => (k.lamp i).factor,
   fun h => Bare.Hand.bounded k.dock h.swarm⟩

variable [OpenWater] [HarborCore] [Service]

lemma reckons :
    (t.office F a m).Regular (m.station U F) (head F a) :=
  ⟨g.life.sent.laws.rules, HarborCore.reckon g.life.keystone.aboard.sail.anchor⟩

lemma dark_room {z : Sheet (x.machine m).N ℚ}
    (v : Valuable (M := x.machine m) (m.station U F) (head F a) z) :
    (t.office F a m).airRoom (m.station U F) z true = ⊥ := by
  have r := g.reckons.reckons v.swarm (g.reckons.rules v).auth
  unfold Office.airRoom
  rw [show (t.office F a m).rate z true = ⊥ from g.dark z.tag.yaw]
  exact r.bot.air.trans ((air _ _).fuse.cut_bot _)

variable [Bare.Hand]

@[instance_reducible]
def mono :
    MonoView (m.station U F) (head F a) (t.office F a m) (t.bill U F a m).reader :=
  g.life.sent.laws.monoView g.clear.glass g.dark_room g.clear.bounded

open Probe Lab

variable {d : σ → ℕ} {l : Stencil σ (Option F)} {r : ℝ}
    {z : Abacus (x.machine m) ℚ (Line ℚ d)} [SwitchgearAPI]

def monitor (v : z.Valid (t.bill U F a m) l r (.id _)) :
    (t.post U F a m z).Monitored :=
  let w := g.life
  let lease := SwitchgearAPI.leased w.sent w.exterior w.polished.toProduction
    v.calibrated.toRuns v.toPlaced
  ⟨g.mono,
   fun e => ((v.loaded w.polished.toSetup).lit e).valuable (by exact of_decide_eq_true rfl) w.sent.fluent.heading,
   fun c f => lease.nav c f,
   lease.stroke⟩

variable [Illumination]

omit [SwitchgearAPI] in
lemma posts {page : Sheet (x.machine m).N ℚ}
    (live : (head F a).Live page.tag) :
    (x.viewer m).Posts (m.station U F) (fun i => (x i).regionSeed)
      page.tag.width ((t.duo F a m).cut page.tag.yaw false) := by
  have f := g.choose_spec
  have w := f.aboard.sail.ward _ _ f.fluent.heading f.fluent.regular.toRates f.lit.stretch
  refine Viewer.posts f.age.lamp f.age.scenery.regionSeed w.toAnchor ?_ (w.protect live false)
  exact fun {b} sw => g.mono.ok (x := ⟨b,page.tag⟩) ⟨sw,live⟩

omit [SwitchgearAPI] [Finite σ] in
lemma banked :
    (t.post U F a m z).Banked (fun i => (x i).regionSeed) :=
  fun _ _ l => g.posts (page := z.plate _ _ _) l

end Backed
end XP.Torches

namespace XP.Shimmer

open Probe Lab

variable {t : Narrow x} {u : Narrow y} {k : Shift x b y} {r : ℝ}
    {d : σ → ℕ} {l : Stencil σ (Option F)}
    (g : Shimmer k F a t u m n r d l)
    (h : Shine k p q s F a t u m n r)

variable [OpenWater] [HarborCore] [Service] [Bare.Hand]
    [SwitchgearAPI] [Illumination]

lemma aligns
    (ad : (k.projector F m n).Admits)
    (sp : (k.projector F m n).Splice (t.beam U F a m g.src) (u.beam V F a n g.tgt)) :
    sp.Align ad h.toAir.plugged (h.left.monitor g.left).fits
      (h.left.monitor g.left).subroll (h.right.monitor g.right).subroll := by
  refine sp.align_port _ _ _ _ h.left.banked h.right.banked ?_ (g.lines h ad)
  filter_upwards [h.toAir.tailwind.issues] with i e
  rintro hit _ _ _ _ X Y f sf
  obtain ⟨p,g,q,s,-,z⟩ := e.choose_spec X Y f 0 sf (Stored.supports_zero ..)
  exact ⟨p,g,s,fun i => ⟨(z i).1,(z i).2.1⟩⟩

end XP.Shimmer
end OAI.NumberTheory.Langlands.LatticeModifications
