module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Spindles
public import OAI.NumberTheory.Langlands.LatticeModifications.HallKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Recorded
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Choir resolutions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT _root_.CategoryTheory DG Filter Supply

variable {I L : Type} {U : UFrame I} {W : UFrame L}
  {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {K : Ac.{0}} [Tensor K] {S : Theme I}
  {π : (W.bind Z).Reindex U}

namespace Lot.Footage

variable {x : Lot K I} {proj : ∀ i : L, H i → I}
  (f : x.Footage W proj)

theorem equivalent (h : f.clips.Valid) (w : x.Varied) :
    f.clips.grove.Equivalent f.inClip where
  coherent := w.basic.coherent
  surj _ _ e := ⟨e,rfl⟩
  ess i := by
    obtain ⟨j,d⟩ := w.matchCore (f.clips.erase.obj i)
    refine ⟨⟨j,i.width,?_⟩,d.exchange w⟩
    have ae := (h.ae _).mp d.rank
    filter_upwards [ae,i.eligible] with l e g
    exact g.replace (congrArg (fun a => a ∘ proj l) d.tokens) rfl e

theorem resolves (h : f.clips.Valid) (l : f.clips.Slack) (w : x.Varied)
    {C : Type} [Category.{0} C] [Preadditive C]
    {D : Type} [AddCommGroup D] {eff : D → Prop}
    {X : (x.grove.seeds eff).Rep C} (g : x.grove.Green X) :
    X.Resolves (f.toSeed eff) :=
  h.resolve_equivalent l (f.equivalent h w) g

end Lot.Footage

namespace Years

variable [Serre.Available.{0}] {x : Years K S} {F : Face} {m : S.Records}

theorem clips_valid (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records) :
    (x.clips π F m).Valid where
  ae _ := π.eventually_iff.symm.trans W.eventually_bind
  year := .of_forall fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩

namespace Choir

variable {p : x.Buttons} {s : ℕ → ℕ}
  (h : x.Choir π p s F m)
include h

theorem slack : (x.clips π F m).Slack := by
  have := h.ci
  exact (x.clips_valid π F m).slack_bij h.bij

variable [EdenLaw] (c : Seal.Mode)

theorem refuge :
    (x.clips π F m).flat.Refuge ((x.scene U F m).gen c) (x.clips π F m).erase :=
  (x.clips_valid π F m).refuge h.slack (h.full.choose_spec.green c)

theorem refugeIce :
    (x.clips π F m).flat.Refuge ((x.scene U F m).gen c) (x.clips π F m).eraseIce :=
  (x.clips_valid π F m).refugeIce h.slack (h.full.choose_spec.green c)

theorem resolvesJoint (w : ∀ᶠ i in U.f, (x i).Wide) :
    ((x.scene U F m).gen c).Resolves ((x.footage π F m).toSeed F.plainHead.eff) :=
  let a := h.full.choose_spec
  (x.footage π F m).resolves (x.clips_valid π F m) h.slack ⟨w,a.hedge_basic⟩ (a.green c)


variable [SealLaw] [CastLaw] [CanvasLaw] [ZenithLaw]

omit [EdenLaw] in
private theorem covered {G : Graph} (u : G.Map (x.scene U F m).seed)
    (r : ((x.scene U F m).gen c).Resolves u) :
    (x.scene U F m).Dense c u :=
  let a := (ZenithLaw.polished h.full.choose_spec).toProduction.valid
  Scene.dense u a.ready (a.tiny _) r

theorem dense :
    (x.scene U F m).Dense c ((x.clips π F m).forget F.plainHead.eff) :=
  covered h c _ (h.refuge c).resolves

theorem denseIce :
    (x.scene U F m).Dense c ((x.clips π F m).eraseIce.box (.id _)) :=
  covered h c _ (h.refugeIce c).resolves

theorem joint (w : ∀ᶠ i in U.f, (x i).Wide) :
    Joint c π x F m :=
  covered h c _ (h.resolvesJoint c w)

end Choir
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
