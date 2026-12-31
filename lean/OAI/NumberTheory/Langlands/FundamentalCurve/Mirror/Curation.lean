module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.OpenAir
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.SectorPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.SectorZero
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SectorSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.MantleBuffer

/-! The B block. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Entangle Var
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}


variable {J : Type} [Fintype J]
variable [PhaseLaws] [TorsionLaws] [SurfaceLaws] [Random.API] [SurfaceTheory]

lemma Mantle.curate [Abel N] [Measured N] (a : Mantle (J → ℤ) s) (L : S.Laws) :
    ∃ R, Curated a R := by
  have h := SurfaceTheory.surface a.room.basic a.room.realizes
  have q := SurfaceTheory.quad a.room.basic h
  have c := SurfaceTheory.compat a.room.basic h
  have hs (i : s.ι) : a.room.sector i = s.sector i := a.sector i
  have hr i : rk (s.sector i) = len C (a.room.piece i) := by
    rw [← hs]; exact a.room.rk_sector _
  refine ⟨⟨a.room.data.chart q a.room.growth,fun i => (a.room.badge i).slope, a.room.degree⟩,
    ⟨⟨fun i => (a.room.badge i).slope_sym,fun i => (a.room.badge i).slope_focus,
      ?_,?_,?_,?_⟩,rfl,fun i => (a.room.badge i).slope_probe,?_⟩⟩
  · intro x A
    dsimp only
    rw [← funext hs,a.room.degree_sup]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [a.room.rk_sector,Badge.slope_probe,mul_comm]
    rfl

  · intro x i U hu
    dsimp only
    rw [Badge.slope_probe,mul_comm]
    exact a.room.sector_le _ _ (by rw [hs]; exact hu)
  · intro x z _
    simp only [Badge.slope_probe]
    exact a.buffered L x z
  · intro k e hk he
    refine a.room.data.blockB a.room.basic q a.room.growth c k e hk (fun x y => ?_)
    rw [he]
    simp only [hr,Badge.slope_probe,Badge.slope_mixed _ hk]
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => mul_comm ..))
  · intro _ U hu
    refine (q.regular_iff_units _).mpr ⟨?_,fun j => ?_⟩
    · change a.room.degree _ _ ≠ ⊥
      rw [a.room.degree_zero]
      simp
    · rw [show MirrorData.unit j = Pi.single j 1 by
        funext i; simp [MirrorData.unit,Pi.single_apply,eq_comm]]
      exact hu _

theorem curation : Curation where achieve := Mantle.curate

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
