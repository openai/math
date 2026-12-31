module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Bar
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tick
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Forward
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Cell laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {s : Scene t C v} {W : R.N}
variable {l : s.ι → (amp t W C).Label G} (p : s.Projects l)
include p

theorem Projects.forward [LengthComplete R.G] {Z Z' f} (hf : Compat t Z Z' f) (E : Set G) :
    ∀ᶠ i in s.F,
      ((glass W C).gen ◁ₐ f).push ((l i).cell Z.1 Z.2 E) ≤ (l i).cell Z'.1 Z'.2 E := by
  by_cases h : MeasurableSet E
  · exact Seen.forward hf (p.showCell Z h) (p.showCell Z' h) (p.frame Z Z' h)
  · refine Eventually.of_forall fun i => ?_
    rw [p.dark i Z h, Mor.push_bot]
    exact bot_le

variable [GermAPI] (Z : Gate L)

theorem Projects.inter {E H : Set G} (e : MeasurableSet E) (h : MeasurableSet H) :
    ∀ᶠ i in s.F, (l i).cell Z.1 Z.2 (E ∩ H) =
      (l i).cell Z.1 Z.2 E ⊓ (l i).cell Z.1 Z.2 H := by
  refine (p.showCell Z (e.inter h)).eq ((p.showCell Z e).inf (p.showCell Z h)) ?_
  unfold screen
  rw [bar_dual _ e h]
  exact s.tick_sup ..

theorem Projects.size [LengthComplete R.G] (valid : (amp t W C).Valid)
    {E : Set G} (e : MeasurableSet E) :
    ∀ᶠ i in s.F, rk ((l i).cell Z.1 Z.2 E) =
      ((amp t W C).S Z.1 Z.2).rank * (haarProb G).real E := by
  filter_upwards [(p.showCell Z e).dist_eq (s.seen_bot Z W)] with i d
  have h := Z.1.bar_le_profile e.compl
  rw [screen, s.δ_tick Z W h le_rfl, p.rank, mul_one,
    Profile.dist_of_le h, Box.mass_bar, Box.mass_profile,
    measureReal_compl e] at d
  have k : ∀ X : (out t C Z W).Cut, rk X = dist X ⊥ := by
    intro X
    rw [dist_comm]
    symm
    refine (rdist_of_le bot_le).trans ?_
    simp
  rw [valid.rankS, s.amp_mult p.rank]
  exact (k _).trans (d.trans (by simp; ring))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
