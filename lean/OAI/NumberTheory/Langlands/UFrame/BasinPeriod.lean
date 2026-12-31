module
public import OAI.NumberTheory.Langlands.UFrame.BasinOre
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Periods and size tests on raw shafts. -/

public section
namespace OAI.NumberTheory.Langlands.UFrame
open scoped Ac
open Filter Topology

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud)
  [Brew] (X Y : (U.brew P).N)

theorem period_shaft {d : ℝ} (f : U.Shaft P X Y)
    (h : ∀ᶠ i in U.f, (P i).W.Period (f i) d) :
    (U.brew P).W.Period (U.bmat P X Y f) d := by
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique ((U.tendsto_brew_rank P X).congr' (h.mono fun _ p ↦ p.rank))
      (U.tendsto_brew_rank P Y)
  · apply (len_faithful _).rk_eq_zero.mp
    refine tendsto_nhds_unique (U.tendsto_crk_bmat P X Y f d)
      (tendsto_const_nhds.congr' (h.mono ?_))
    exact fun _ p ↦ ((len_faithful _).rk_eq_zero.mpr p.delay).symm
  · obtain ⟨t, e⟩ := exists_gt (max d 0)
    apply ((U.brew P).W.reaches_iff_crk e).mpr
    exact tendsto_nhds_unique
      (((U.tendsto_crk_bmat P X Y f t).sub (U.tendsto_crk_bmat P X Y f d)).congr'
        (h.mono fun _ p ↦ p.reaches.crk_sub ((le_max_left ..).trans e.le)))
      (tendsto_const_nhds.mul (U.tendsto_brew_rank P Y))

theorem null_shaft {d : ℝ} (f : U.Shaft P X Y) (h : U.shaft P d X Y f = 0) :
    Tendsto (fun i ↦ (P i).W.crk d (f i)) U.f (𝓝 0) := by
  have e : (U.brew P).W.crk d (U.bmat P X Y f) = 0 := (len_faithful _).rk_eq_zero.mpr h
  exact e ▸ U.tendsto_crk_bmat P X Y f d

theorem unit_shaft (d : ℝ) (f : U.Shaft P X Y) (h : (U.bmat P X Y f).IsIso) :
    Tendsto (fun i ↦ (P i).W.crk d (f i)) U.f
      (𝓝 (max d 0 * (U.brew P).W.rank X)) := by
  have i := ((U.brew P).W.win d).map_isIso h
  have e : (U.brew P).W.crk d (U.bmat P X Y f) = max d 0 * (U.brew P).W.rank X :=
    ((len_faithful _).isIso_iff.mp i).1.trans ((U.brew P).W.len_eval d X)
  exact e ▸ U.tendsto_crk_bmat P X Y f d

end OAI.NumberTheory.Langlands.UFrame
