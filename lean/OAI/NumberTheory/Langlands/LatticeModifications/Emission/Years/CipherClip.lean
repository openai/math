module

public import OAI.NumberTheory.Langlands.LatticeModifications.CipherWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DialGlass
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-! # Beacon recording -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open _root_.CategoryTheory Probe Lab Supply PIT _root_.Filter

-- Keep projection costs down.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}]
variable {I L : Type} {U : UFrame I} {W : UFrame L}
  {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {K : Ac.{0}} [Tensor K] {S : Theme I}
  {π : (W.bind Z).Reindex U}
  {x : Years K S}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
  {σ : Type} [Finite σ] {d : σ → ℕ}

abbrev GlassTruss (x : Years K S) (π : (W.bind Z).Reindex U) (m : S.Records) :=
  Heart.Truss W Z U (x.viewer m).colors π.piece

abbrev rowBill (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records) (i : L) :=
  ((x.pull (π.piece i)).stage (Z i)).bill F (m.pull (π.piece i))

namespace Choir

variable (h : x.Choir π p s F m)
  (q : GlassTruss x π m)
include h

def panes [Bare.Hand]
    {a : Abacus (x.machine m) Idle (Line ℚ d)} {t : Stencil σ F} {r}
    (v : a.Valid ((x.stage U).bill F m) t r (.id _)) :
    (x.clips π F m).Panes F.plainHead ((x.stage U).bill F m) (x.rowBill π F m)
      q.E a (fun i => a.retake (π.piece i)) :=
  (x.clips π F m).panesView F.plainHead ((x.stage U).bill F m) (x.rowBill π F m)
    (x.viewer m) a q (x.clips_valid π F m)
    (fun _ _ w => .of_forall fun _ => white_more w)
    (fun _ j => h.full.glow v _ j)


variable [Forge.DialLaw]

theorem beaconRows [Encodable σ] {l : Daylot σ} (g : l.Ok F s) :
    ∀ᶠ i in W.f, ((x.beacon p l F m).retake (π.piece i)).Valid
      (x.rowBill π F m i) (l.stencil F) 1 (.id _) :=
  h.rows.mono fun i r => by
    rw [←beacon_pull l]
    exact r.choose_spec.beacon g

theorem anchorRows :
    ∀ᶠ i in W.f, ((x.anchor p s F m).retake (π.piece i)).Valid
      (x.rowBill π F m i) (F.window F) 1 (.id _) :=
  h.rows.mono fun i r => by
    rw [←anchor_pull]
    exact r.choose_spec.anchor

include q

theorem recorded [Bare.Hand] [ZenithLaw] [EdenLaw] [SealLaw] [CastLaw] [CanvasLaw]
    [Test.RFLaw] [PackLaw] [PileLaw] (c) : Recorded c π x F m where
  valid := x.clips_valid ..
  sampled := by
    have e : (bareDepot K c).scan x π F m = x.sing π F m c := withTarget_eq _
    rw [e]
    have := h.ci
    have a := h.full.choose_spec.anchor
    have v := ZenithLaw.polished h.full.choose_spec
    exact Clippings.Panes.emulates (h.panes q a) q.scales (h.dense c)
      F.window_covers (a.high v.toProduction.toStocked F.window_enters) tendsto_const_nhds
      v (h.rows.mono fun _ r => ZenithLaw.polished r.choose_spec) a h.anchorRows

end Choir
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
