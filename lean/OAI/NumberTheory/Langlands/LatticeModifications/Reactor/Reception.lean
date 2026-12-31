module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# One-word hypothesis of horizontal accessibility

`Heard` asks for *some* approved deck of ordinary cuts for one stationary donor such that
even one unary entry (varying over the years) is horizontally available. The deck is actual
(i.e., for the single donor); the horizontal hypothesis can be on just an approximate
realization on an amplified wire, allowing also a background spectator interval.
`Heard.sample` extracts such a word at a single admissible microscopic rate. Units in these
hypotheses are **arithmetic ranks** on the physical wires of actual cuts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

open Supply Legation Tender Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {M R : WireSys C} {X : C}

/-- Can approximate this actual cut from level M, allowing an amplified presentation.
For a spectator with a floor `a` and ceiling `b` we want (horizontally) the cut freely
allowing `a` plus the product of the desired cut with `b`. Accuracy relative to signal. -/
def Reached (r : M.Emb R) (p : R.pred X) : Prop :=
  ∃ D, ∃ a b : R.pred D, a ≤ b ∧ rk a < rk b ∧ ∃ c : M.pred (X ⊗ₒ D),
    rdist (r c) (R.ten.lcyl X a ⊔ R.ten.rect p b) ≤
      (1 / 100 : ℝ) * rk p * (rk b - rk a)

lemma Reached.literal (r : M.Emb R) (p : M.pred X) : Reached r (r p) := by
  refine ⟨tUnit C, ⊥, ⊤, bot_le, by simp, M.ten.cyl _ p, ?_⟩
  simpa using M.rk_nonneg p

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N}

/-- An actual approved plan reaches at least one unary (nonempty single-slot) ordinary
entry in the deck, possibly varying with year. -/
def Heard (x : Row S W) (f : Face) : Prop :=
  ∃ (I : Type) (U : UFrame I) (d : Deck U), d.Valid ∧ d.Nonempty ∧
    ∃ p, Agenda.OK (agendas (actual x.o (fun _ => x.t))) d p ∧
    ∃ᶠ i in U.f, ∃ A : Badges, A ⊆ (d.tray i).badges ∧ A.slots.card = 1 ∧ A.face ⊆ f ∧
      Reached x.turn (p i (A.withZoom (d.tray i).badgeZoom))

/-- Accessibility just in one microscopic limit. -/
def Sample (x : Row S W) (f : Face) : Prop :=
  ∃ (I : Type) (U : UFrame I), ∃ A z, Rate U f A z ∧
    ∃ p, Pass (actual x.o (fun _ => x.t)) U A z p ∧
      ∃ᶠ i in U.f, Reached x.turn (p i)

theorem Heard.sample {x : Row S W} {f : Face} (h : Heard x f) : Sample x f := by
  obtain ⟨I, U, d, v, hn, p, hp, h⟩ := h
  let z j := (d.tray j).badgeZoom
  -- Work at one inner epoch of the deck, where badges are frozen and speeds admissible.
  obtain ⟨i, hr, hp', hi⟩ := (v.race.and ((hp.checks d (Finset.Subset.refl _) hn).and
    (d.epoch.eventually_iff.mp (Ultrafilter.frequently_iff_eventually.mp h)))).exists
  -- Pin down the badge set (zoom still moving).
  let P : Finset Badges := (d.tray i).badges.powerset
  have : ∃ᶠ j in (d.epoch.inn i).f, ∃ A : ↥P,
      (A : Badges).slots.card = 1 ∧ (A : Badges).face ⊆ f ∧
        Reached x.turn (p j (lot A z j)) := by
    apply Eventually.frequently
    filter_upwards [hi, hr.sync] with j hj s
    rw [← s.badges] at hj
    exact let ⟨A, a, b⟩ := hj; ⟨⟨A, Finset.mem_powerset.mpr a⟩, b⟩
  obtain ⟨⟨A, ha⟩, hf⟩ := frequently_exists.mp this
  replace ha := Finset.mem_powerset.mp ha
  obtain ⟨_, hc, hs, _⟩ := hf.exists
  refine ⟨I, d.epoch.inn i, A, z, ⟨⟨hs, hr.flight.mono ha⟩, hc⟩, fun j => p j _, ?_,
    hf.mono (fun _ e => e.2.2)⟩
  -- Agenda checks give all the desired ordinary tests.
  refine pass_iff.mp (fun n => ?_) hc
  filter_upwards [hp' n, hr.sync] with j hj s
  rw [s.badges] at ha
  exact hj _ (Badges.withZoom_mono ha)

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
