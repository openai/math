module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

/-!
# Calibration selections

The data `SelectedScales` include price samples and corresponding archimedean
embeddings, for each packet, at each macro-index and cloud-index.
Refining the macro-ultrafilter frees us from countable enumerations
of arithmetic tests / height bounds.

`Focus` is the basic clause asserting good archimedean bounds from
a cheap mean-cost prescription. There is no requirement of a single
embedding working simultaneously for all prescriptions.

This is setup for our version of Schanuel manuscript K. In particular
we'll also want agreement for measurements involving the samples
themselves (row tests).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Places Presentation
open scoped Topology

/-- ThermalScale data are prescribed (independent of price samples). -/
abbrev Plan.sky (p : Plan) (n : ℕ) : ThermalScale ℕ where
  U := cloud
  eps := p.t n
  temp := p.t n
  eps_pos := p.t_pos n
  eps_lim := p.t_small n
  temp_le _ := le_rfl
  temp_pos := p.t_pos n

abbrev Rack.post (X : Rack) (p : Plan) (n : ℕ) : ThermalReg (p.sky n) := (X n).post _

structure SelectedScales (p : Plan) where
  I : Type
  V : Ultrafilter I
  n : I → ℕ
  tendsto : Tendsto n V p.U
  σ : I → p.P → ℕ → Arch
  mem (i s b) : σ i s b ∈ p.packet (n i) s
  price (i : I) (s : p.P) (b : ℕ) : ThermalPrice.Thermal (p.t (n i) b)

namespace SelectedScales

variable {p : Plan} (f : SelectedScales p)

/-- Each sample sequence furnishes a cloud environment. -/
abbrev env (i : f.I) (s : p.P) : Env ℕ where
  U := cloud
  eps := p.t (f.n i)
  eps_pos := p.t_pos (f.n i)
  eps_zero := p.t_small (f.n i)
  t := p.t (f.n i)
  t_le _ := le_rfl
  price := f.price i s
  side _ := .east

lemma eventually {Q : ℕ → Prop} (h : ∀ᶠ n in p.U, Q n) :
    ∀ᶠ i in f.V, Q (f.n i) := f.tendsto.eventually h

lemma eventually_iff {Q : ℕ → Prop} :
    (∀ᶠ i in f.V, Q (f.n i)) ↔ ∀ᶠ n in p.U, Q n := by
  refine ⟨fun h => ?_, f.eventually⟩
  by_contra hn
  have g : ∀ᶠ n in p.U, ¬ Q n := Ultrafilter.eventually_not.mpr hn
  obtain ⟨_,h₁,h₂⟩ := (h.and (f.eventually g)).exists
  exact h₂ h₁

lemma K_grows : Tendsto (fun i => p.K (f.n i)) f.V atTop := p.K_grows.comp f.tendsto
lemma h_grows : Tendsto (fun i => p.h (f.n i)) f.V atTop := p.h_grows.comp f.tendsto

/-- Cheap mean cost gives a favorable bound for prescribed observables
along every selected packet. -/
def Focus : Prop :=
  ∀ (c : ℕ → ℕ → Place → ℝ),
    (∀ᶠ n in p.U, ∀ᶠ b in cloud, Light (c n b) ∧ ∀ v, 0 ≤ c n b v) →
    p.Cheap (fun n b => (p.μ n).mean (c n b)) →
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud,
      p.t (f.n i) b * c (f.n i) b (.arch (f.σ i s b)) ≤ 1 / p.h (f.n i) ^ 6

/-- Convenience principle: choose the payment functions in a height bound. -/
lemma Focus.choose {f : SelectedScales p} (h : f.Focus)
    (r : ℕ → ℕ → Place → ℝ → Prop)
    {d : ℕ → ℕ → ℝ} (hd : p.Cheap d)
    (hr : ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      ∃ c, Light c ∧ (∀ v, 0 ≤ c v) ∧ (p.μ n).mean c ≤ d n b ∧ (∀ v, r n b v (c v))) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud, ∃ x, 0 ≤ x ∧
      p.t (f.n i) b * x ≤ 1 / p.h (f.n i) ^ 6 ∧ r (f.n i) b (.arch (f.σ i s b)) x := by
  obtain ⟨c, hc⟩ := (hr.mono fun _ hn => hn.choice).choice
  have hc₁ := hc.mono fun _ hn => hn.mono fun _ hb => And.intro hb.1 hb.2.1
  have hc₂ := hd.mono (hc.mono fun _ hn => hn.mono fun _ hb => hb.2.2.1)
  filter_upwards [h c hc₁ hc₂, f.eventually hc] with i hi ei s
  filter_upwards [hi s, ei] with b hb eb
  exact ⟨_, eb.2.1 _, hb, eb.2.2.2 _⟩

end SelectedScales

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
