module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet
public import OAI.NumberTheory.Langlands.RideLaw

/-! # Canonical passive actors in summer windows -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open DG PIT Supply
open _root_.CategoryTheory Filter

noncomputable section

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}


/-- Prerequisites for canonical performers. -/
class SummerLaw : Prop where
  db : Db.Law
  bup : BUP.Law
  cast : CastLaw
  canvas : CanvasLaw
  wind : WindLaw
  screen : ScreenLaw
  ride : RideLaw
  sweet :
    ∀ {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
      {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
      [Serre.Available.{0}] (h : x.Sweet U F m),
      U.CI ∧ h.watts.Coherent ∧ (x.tome U F m).Bound ∧
        ∃ b, (x.tome U F m).bill.Production F.cone b

attribute [local instance] SummerLaw.db SummerLaw.bup SummerLaw.cast SummerLaw.canvas
  SummerLaw.wind SummerLaw.screen SummerLaw.ride

variable [SummerLaw] [Serre.Available.{0}]

section metal
variable {B : I → Bench} [U.CI] {s : Bench.Setting U B}
  {w : s.Watts} (hw : w.Coherent)

/-- The metal performance is chosen using only the family of benches,
frame, setting, and coherent watts. -/
def carol : Performance s.coin.metal.C (Bench.thread U B) :=
  (WindLaw.metal w hw).choose

lemma carol_amplifies : w.wick.Amplifies s.coin (carol hw) :=
  (WindLaw.metal w hw).choose_spec

end metal

namespace Sweet

variable (h : x.Sweet U F m) (c : Seal.Mode)

local notation "B" => x.tome U F m

include h

lemma ci : U.CI := (SummerLaw.sweet h).1

lemma coherent : h.watts.Coherent := (SummerLaw.sweet h).2.1

lemma bound : (B).Bound := (SummerLaw.sweet h).2.2.1

lemma production : ∃ b, (B).bill.Production F.cone b := (SummerLaw.sweet h).2.2.2

abbrev liner := h.leaf h.bound

lemma liner_bare : h.liner.Bare := h.bare _

abbrev mint := letI := h.ci; h.setting.coin

abbrev gauge :=
  letI : (B).U.CI := h.ci
  h.liner.glass F.cone c

def ready : (h.gauge c).Ready := by
  letI : (B).U.CI := h.ci
  have k : Nonempty (h.gauge c).Ready := by
    obtain ⟨_, p⟩ := h.production
    exact h.liner_bare.ready p
  exact Classical.choice k

abbrev prompt : (B).Prompt F.cone c (x.choir U) :=
  letI : (B).U.CI := h.ci
  h.liner.wind h.watts (h.ready c)

lemma gauge_look :
    (h.gauge c).look = (B).studio.look h.mint F.cone c := rfl

abbrev peal : Performance h.mint.metal.C (x.choir U) :=
  letI := h.ci; carol h.coherent

lemma amplifies : h.watts.wick.Amplifies h.mint h.peal :=
  letI := h.ci; carol_amplifies h.coherent

lemma screening : (h.prompt c).Screening h.peal := by
  let : (B).U.CI := h.ci
  obtain ⟨_, p⟩ := h.production
  exact ScreenLaw.go p (h.liner_bare.wind _ h.isOpen) h.amplifies

abbrev gallery :=
  (h.peal.concert.exists_posts (B).studio.test.T.bar).choose

lemma posts : h.peal.concert.Posts h.gallery :=
  (h.peal.concert.exists_posts _).choose_spec

/-- The chosen passive performers on the bare venue. -/
def actor : Performance (x.venue U c F m).C (x.choir U) :=
  (h.screening c h.gallery h.posts).choose

lemma lights : (h.prompt c).Lights (h.actor c) :=
  (h.screening c h.gallery h.posts).choose_spec.1

lemma sends : (h.prompt c).Sends (h.actor c) h.gallery :=
  (h.screening c h.gallery h.posts).choose_spec.2.1

lemma displays : (h.prompt c).Displays (h.actor c) h.peal :=
  (h.screening c h.gallery h.posts).choose_spec.2.2

lemma revel :
    (x.venue U c F m).Revel Bench.Thread.wt (h.actor c) := (h.lights c).revel

lemma rides :
    h.isOpen.carriage.Rides ((B).gen F.cone c).trace (h.actor c).action := by
  obtain ⟨_, p⟩ := h.production
  obtain ⟨_, e, _⟩ := (h.lights c).plays
  exact RideLaw.of_plays p.valid e

end Sweet

end

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
