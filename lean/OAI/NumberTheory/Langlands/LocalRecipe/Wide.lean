module

public import OAI.NumberTheory.Langlands.LocalRecipe.Moderate
public import OAI.NumberTheory.Langlands.Length.Profile

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

section

variable {A : Ac} [Abel A] [TauDepth A] [Measured A] [LocalCore A]
variable (e : Eval A) (X : A)

theorem initial_zero_iff : (evlen e).profile X 0 = 0 ↔ evlen e X = 0 := by
  rw [le_antisymm_iff, and_iff_left ((evlen e).profile_nonneg X 0),
      (evlen e).profile_zero_le_iff]
  simp only [mul_zero]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := LocalCore.torsion X
    exact le_antisymm
      (((evlen e).h_killed (killed_iff_tau.mpr ht)).symm.trans_le (h t))
      ((evlen e).nonneg _)
  · exact fun h t => ((evlen e).h_le X t).trans_eq h

/-- Two readings of "width ≤ t at evaluation e". -/
theorem end_zero_iff {t} (ht : 0 ≤ t) :
    (evlen e).profile X t = 0 ↔ (evlen e).sb (D t X) = 0 := by
  have h := (evlen e).profile_D X ht (le_refl 0)
  rw [add_zero] at h
  rw [← h]
  exact initial_zero_iff ..

end

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

/-- Like Moderate, but constrain width at almost every evaluation for the selected law. -/
def Wide (x : ∀ i, C i) : Prop :=
  (∃ d, 0 ≤ d ∧ ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i,
    (evlen e).profile (x i) (R.depth i d) = 0) ∧ R.Budget x

variable {R} {x y : ∀ i, C i}

theorem Moderate.wide (hx : R.Moderate x) : R.Wide x := by
  obtain ⟨d, hd, h⟩ := hx.1.pos
  exact ⟨⟨d, hd.le, h.mono (fun _ hi =>
    Eventually.of_forall fun _ => Length.profile_killed _ hi)⟩, hx.2⟩

theorem Wide.mono (hx : R.Wide x) (hb : R.Budget y)
    (h : ∀ i e t, (evlen e).profile (y i) t ≤ (evlen e).profile (x i) t) : R.Wide y := by
  obtain ⟨d, hd, w⟩ := hx.1
  exact ⟨⟨d, hd, w.mono fun i wi => wi.mono fun e we =>
    le_antisymm ((h i e _).trans_eq we) ((evlen e).profile_nonneg _ _)⟩, hb⟩

theorem Wide.bip (hx : R.Wide x) (hy : R.Wide y) : R.Wide (fun i => bip (x i) (y i)) := by
  obtain ⟨d, hd, wx⟩ := hx.1
  obtain ⟨d', _, wy⟩ := hy.1
  refine ⟨⟨max d d', le_max_of_le_left hd, ?_⟩, hx.2.bip hy.2⟩
  filter_upwards [wx, wy] with i wx wy
  filter_upwards [wx, wy] with e wx wy
  apply le_antisymm _ (Length.profile_nonneg ..)
  rw [Length.profile_bip]
  exact add_nonpos
    (((evlen e).profile_anti _ (R.depth_mono i (le_max_left ..))).trans_eq wx)
    (((evlen e).profile_anti _ (R.depth_mono i (le_max_right ..))).trans_eq wy)

variable (R)

/-- Plan with evaluated width convention. -/
@[instance_reducible] def wider : ULPlan U C where
  weight i := (R.mean i).en
  ok := R.Wide
  ok_zero := R.moderate_zero.wide
  ok_bip := Wide.bip
  ok_monic _ h hy := hy.mono (hy.2.monic (Eventually.of_forall h))
    (fun i e => (evlen e).profile_monic (h i))
  ok_epic _ h hx := hx.mono (hx.2.epic (Eventually.of_forall h))
    (fun i e => (evlen e).profile_epic (h i))

theorem trim (hy : R.Wide y) :
    ∃ x, R.Moderate x ∧
      (∃ f : ∀ i, Mor (x i) (y i), ∀ i, (f i).Monic) ∧
      (∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (x i) = R.scale i e (y i)) ∧
      R.wider.mass x = R.wider.mass y := by
  obtain ⟨d, hd, h⟩ := hy.1
  let k i := K (R.depth i d) (y i)
  have m (i) := (k i).incl_monic
  have keep : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (k i).obj = R.scale i e (y i) := by
    filter_upwards [h] with i hi
    filter_upwards [hi] with e he
    rw [scale_apply, scale_apply]
    congr 1
    change (evlen e).sb (K _ _) = _
    rw [Length.sb_K]
    rw [end_zero_iff _ _ (R.depth_nonneg i hd), Length.sb_D, sub_eq_zero] at he
    exact he.symm
  refine ⟨_, ⟨⟨d, Eventually.of_forall fun i => killed_K _ (y i)⟩,
    hy.2.monic (Eventually.of_forall m)⟩, ⟨_, m⟩, keep,
    tendsto_nhds_unique ((R.wider.tendsto_mass _).congr' ?_) (R.wider.tendsto_mass y)⟩
  exact keep.mono fun _ hi => congrArg ENNReal.ofReal (integral_congr_ae hi)

instance : R.wider.FiniteMass where
  ne_top y hy := by
    obtain ⟨_, hx, _, _, h⟩ := R.trim hy
    rw [← h]
    exact ULPlan.FiniteMass.ne_top (P := R.plan) hx

end OAI.NumberTheory.Langlands.LocalRecipe
