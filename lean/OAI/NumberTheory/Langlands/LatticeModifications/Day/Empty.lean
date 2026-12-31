module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Accrue
import OAI.NumberTheory.Langlands.LatticeModifications.StitchingTint
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Oyster
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PurchaseDay

/-!
# The empty station

Cofi automatically holds on the empty patch.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open ArithmeticIntersections Arith Solo Stay Supply Emission Cuisine Tide ArithmeticShtukas Choreo _root_.Filter

section
  private theorem paint_top {C D H : Ac} [Abel C] [Abel D] [Abel H]
      {x : C} {y : D} {L : AF C H} {R : AF D H} {s : IsoA (L x) (R y)} :
      Paints L R s ⊤ ⊤ := by
    rw [Paints, AF.sub_top, AF.sub_top, Mor.push_top]
    exact s.hom_isIso.epic.range
end

open scoped AG.Concrete Concrete

attribute [local instance] sprintKit Lander.printedKit

variable [DayKit] [Reamp.{0}]

theorem empty_cofi :
    ∀ᶠ z in daytime,
      ∀ {P : Stay z.W} {a : z.S.QuakeShape} {t : Terrain P.l fun _ => a}
        {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} [U.CI] {d : Deck U} {m},
        P.Scene t θ j z.d → (P.pulp t).RankDeck θ.pair.face d m →
          P.Cofi t θ j U m (some ⊥) := by
  filter_upwards [procurement] with z p
  intro P a t θ j I U _ d m v rank h Ω aΩ q w
  obtain rfl := bot_unique (Worth.Patch.allows_some.mp aΩ)
  obtain ⟨y, s, c⟩ := p.mirror v rank

  -- Find strictly higher pearls.
  have high := w.add w.1.supports w.1.nonneg
  obtain ⟨l, r, e⟩ := pearls_exact (f := P.playing) h high.1
  have lt : q < q + q := by
    have : θ.pair.x ∈ θ.pair.face.slots := by simp [h.good.slots]
    obtain ⟨i, b⟩ := w.1.positive _ this
    exact lt_add_of_pos_right _ ⟨w.1.nonneg, fun le => b.not_ge (le _)⟩
  let n := jewel h l r (Pair.Illum.Pearl.joint h l r)
  have hi : (θ.high j).Wide n.fare := show (θ.high j).Wide (l.fare + r.fare) from e.symm ▸ high

  refine ⟨l, r, ⟨Pair.Illum.Pearl.joint h l r, ⊤, ?_, ?_⟩, e.symm ▸ lt⟩
  · -- Rectangular
    have hs : (P.playing.see U).Faithful :=
      (Stock.Step.functor_scales U _ (fun _ => P.playing.scale)).faithful_one
    intro b eq
    rw [Mor.pull_top, Mor.pull_top, ← AF.sub_top (P.playing.see U)] at eq
    rw [hs.sub_injective eq]
    exact Pair.stepBank.top
  · -- Earns
    let u : (((P.pulp t).jump y U).calendar.harbor θ.pair.face m ((P.pulp t).project m)).Band :=
      ⟨_, fun _ => id, c.plug.whole⟩
    apply (c.accrues_iff v n.valid hi ⊥ ⊤ u).mpr
    obtain ⟨_, sw, -⟩ := (c.valid_shadow n.valid).swell c.booked.claim.ready.xy
    rw [(c.booked.claim.good.earns hi sw).bot]
    exact paint_top

end OAI.NumberTheory.Langlands.LatticeModifications.Day
