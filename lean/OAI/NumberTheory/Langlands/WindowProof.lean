module

public import OAI.NumberTheory.Langlands.LocalRecipe.WindowDisplay
import OAI.NumberTheory.Langlands.LocalRecipe.Reader.WindowIntegral
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Profile

/-! # Completion of the two products limit proof -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable (R : LocalRecipe U C)
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]

variable {X Y X' Y' Z Z' : R.cat} {d : ℝ}

theorem rawComp_image (e : Eval R.cat) (hd : 0 ≤ d)
    (hx : R.Shallow d X) (hy : R.Shallow d Y) :
    (evlen e).rk (R.rawComp d X Y) =
      ∫ t in (0:ℝ)..d, (evlen e).profile X (d-t) * (evlen e).profile Y t := by
  obtain ⟨A,hA⟩ := R.exists_reader e
  have k : evlen e = A.length := by
    ext Z
    exact tendsto_nhds_unique (hA Z) (A.reads Z)
  rw [Length.rk, rawComp, ← ULPlan.sub_range]
  rw [k]
  apply tendsto_nhds_unique (A.tendsto_sb (X ⋆ₒ Y) _)
  refine (A.tendsto_reflected X Y hd).congr' ?_
  filter_upwards [A.over.eventually hx, A.over.eventually hy] with j x y
  let i := j.1
  let f t := (evlen j.2).profile (X.rep i) (R.depth i d - t) *
    (evlen j.2).profile (Y.rep i) t
  change _ = (evlen j.2).sb (winComp _ _ _).range / R.depth i 1
  rw [winComp_image j.2 (R.depth_nonneg i hd) x y]
  change _ = (∫ t in (0:ℝ)..R.depth i d, f t) / R.depth i 1
  calc
    _ = ∫ t in (0:ℝ)..d, f (R.depth i 1 * t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← R.depth_eq i]
      unfold Reader.slope f
      rw [R.depth_sub]
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left f (R.positive i).ne',
        mul_zero, ← R.depth_eq i, smul_eq_mul, div_eq_inv_mul]

theorem passage_image (e : Eval R.cat) (hd : 0 ≤ d)
    (hx : Killed d X) (hy : Killed d Y) :
    (evlen e).rk (R.passage d X Y) =
      ∫ t in (0:ℝ)..d, (evlen e).profile X (d-t) * (evlen e).profile Y t := by
  obtain ⟨a,ha⟩ := Display.exists_shallow hx
  obtain ⟨b,hb⟩ := Display.exists_shallow hy
  rw [← (evlen e).rk_epic_seq (a.tensor b).e.hom_epic (R.passage d X Y),
    a.sees_passage b ha hb, Length.rk_seq_monic _ _ (a.star b).e.hom_monic]
  exact (R.rawComp_image e hd ha hb).trans (intervalIntegral.integral_congr fun t _ => by
    rw [Length.profile_iso _ a.e, Length.profile_iso _ b.e])

@[instance_reducible] def window : WindowTensor R.plan.cat where
  leftExact := R.sLeft_leftExact
  tau_star t X Y := by
    rw [← R.map_tau, ← R.map_tau, ← map_swl]
    exact R.plan.map_congr _ _ fun i => tau_star _ (X.rep i) (Y.rep i)
  profile_star e X Y := R.products X Y (X ⋆ₒ Y)
    (Eventually.of_forall fun i => Eventually.of_forall fun _ t =>
      profile_star _ (X.rep i) (Y.rep i) t) e
  winPref := R.pref
  winPref_nat d := R.pref_nat d
  winPref_mono d X := by
    unfold pref
    apply ULPlan.map_monic
    exact Eventually.of_forall fun _ => winPref_mono _ _
  winPref_exact d X := by
    unfold pref
    rw [← R.map_tau]
    apply ULPlan.map_exact
    exact Eventually.of_forall fun _ => winPref_exact _ _
  winPref_triangle d X Y := by
    unfold pref
    rw [← map_swr, ← map_sAssoc_hom, ← map_sBraid_hom,
      ← ULPlan.map_seq, ← map_swl, ← ULPlan.map_seq]
    exact R.plan.map_congr _ _ fun i => winPref_triangle _ (X.rep i) (Y.rep i)
  up_winPref h X := by
    unfold pref
    erw [up_zoom, ← map_swl, ← ULPlan.map_seq]
    exact R.plan.map_congr _ _ fun i => up_winPref (R.depth_mono i h) (X.rep i)
  winComp := R.passage
  winComp_nat := R.passage_nat
  winComp_braid := R.passage_braid
  winComp_assoc := R.passage_assoc
  winComp_unit := R.passage_unit
  winComp_subdivide h hx hy _ := R.passage_subdivide h hx hy
  winComp_image e := R.passage_image e

end OAI.NumberTheory.Langlands.LocalRecipe

namespace OAI.NumberTheory.Langlands

instance : WindowLimitsKit where
  ok R := ⟨{
    window := R.window
    pref _ _ := rfl
    comp _ _ _ hx hy := (R.passage_eq hx hy).symm
  }⟩

end OAI.NumberTheory.Langlands
