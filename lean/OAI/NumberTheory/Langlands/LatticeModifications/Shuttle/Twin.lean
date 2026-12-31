module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Zipper
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Zipper.Biceps
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight

/-!
# Buying paired daywheels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG Probe PIT Supply

namespace Zipper

variable {I D σ : Type} {M : Machine I} [AddCommGroup D] [Finite σ] {d : σ → ℕ}

def ruler (A B : Atlas M d) (θ : σ → ℚ →+ Entry I D) :
    Ruler M D (Line ℚ (both d)) where
  reel := {
    packet a := box A B a.level
    map {a b} f := arrow (a := a.level) (b := b.level) A B f
  }
  tag a := Atlas.tag 0 θ (fst a.level) + Atlas.tag 0 θ (snd a.level)

end Zipper

namespace Twin

open Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  [Serre.Available.{0}] (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records)

section

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    (q : Ruler (x.machine m) Idle (Line ℚ d))
    (R : (σ → ℂ) → F → ℂ)
    (s : Lab.Stencil σ F)

def Redeemable {Y : Metal} (r : ℝ) (j : Light (x.venue U .direct F m).C Y d) : Prop :=
  ∀ ⦃w z⦄, w ∈ Probe.upper → (x.venue U .direct F m).P.Redeems (R w) z →
    Light.Glows j ((x.venue U .direct F m).P.price z) w r

/-- Together with calibration, produce a light for the entire feed (and restrictions).
The stencil itself needn't be full. Redemption permits displaying along a
boundary subface, at a different internal price with the same fare. -/
structure Licensed : Prop where
  calibrated : q.Calibrated (x.edict m U F) s
  prize {G : Graph} {f : G.Map ((x.stage U).bill F m).seeds} {t r}
    (k : (Abacus.mk t q).Placed ((x.stage U).bill F m) r f)
    {Y : Mint ((x.stage U).bill F m).reader.heart} (y : Y.Good 1) :
    ∃ j : Light (x.venue U .direct F m).C Y.metal d, Redeemable x U F m R r j ∧
      Light.Draws j ((((Abacus.mk t q).roll ((x.stage U).bill F m)).pre f).post Y.up)
        (((x.scene U F m).gen .direct).pre f)

variable {x U F m q R s}

theorem Licensed.mark (k : Licensed x U F m q R s) {p s' d'}
    (h : x.Age U p s' d' F m) {t r} (mark : x.AtMark U m F r t)
    {Y : Mint ((x.stage U).bill F m).reader.heart} (y : Y.Good 1) :
    ∃ j : Light (x.venue U .direct F m).C Y.metal d, Redeemable x U F m R r j ∧
      Light.Draws j (((Abacus.mk t q).roll ((x.stage U).bill F m)).post Y.up)
        ((x.scene U F m).gen .direct) :=
  k.prize (mark.placed h k.calibrated.accepts) y

end

variable {x U F m} {s : ℕ → ℕ} {p : x.Buttons} {A : Face}
  (P R : x.Daywheel p s m A)

omit [Serre.Available] in
abbrev joint : Ruler (x.machine m) Idle (Line ℚ (Zipper.both (A.degrees s))) :=
  Zipper.ruler P.atlas R.atlas (fun a => (A.rays a).path)

omit [Serre.Available] in
lemma tag (a) : (joint P R).tag a = Entry.net (A.extend (Zipper.fst a.level)) +
    Entry.net (A.extend (Zipper.snd a.level)) :=
  congrArg₂ (· + ·) (Atlas.tag_rays ..) (Atlas.tag_rays ..)

variable (U F)

structure Solo : Prop where
  ready : P.Ready U F
  usage : Usage U m.kit F (x.edict m U F).roles P.atlas.whole
  licensed : Licensed x U F m P.ruler (A.route F) (A.window F)

structure Cert : Prop where
  first : Solo U F P
  second : Solo U F R
  couple : Zipper.Couple P.atlas R.atlas (x.edict m U F)
    (fun a => (A.rays a).path) (A.window F)
  both : Licensed x U F m (joint P R)
    (fun w => A.route F (Zipper.fold A ℂ w)) (Zipper.mirror (A.window F))

class Law : Prop where
  pair : ∀ {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      [Serre.Available.{0}] {x : Years K T} {U : UFrame I} {p s d F m},
    x.Age U p s d F m → ∀ (A : Face), A ⊆ F → A.slots = F.slots →
      ∃ P R : x.Daywheel p s m A, Cert U F P R

end Twin

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
