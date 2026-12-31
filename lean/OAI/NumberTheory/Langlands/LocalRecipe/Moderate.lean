module

public import OAI.NumberTheory.Langlands.LocalRecipe.Recipe
public import OAI.NumberTheory.Langlands.CatPlan

import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Moderation

Closed under subquotients and extensions; bounded mean length.
See calculus:localmodel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable {R : LocalRecipe U C} {x y z : ∀ i, C i}

theorem Thin.pos (hx : R.Thin x) :
    ∃ d, 0 < d ∧ ∀ᶠ i in U.f, Killed (R.depth i d) (x i) := by
  obtain ⟨d,h⟩ := hx
  exact ⟨max d 1, one_pos.trans_le (le_max_right _ _),
    h.mono fun i hi => hi.mono (R.depth_mono i (le_max_left _ _))⟩

theorem Budget.pos (hx : R.Budget x) :
    ∃ b, 0 < b ∧ ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, (evlen e).profile (x i) 0 ≤ b := by
  obtain ⟨b,h⟩ := hx
  exact ⟨max b 1, one_pos.trans_le (le_max_right _ _),
    h.mono fun _ hi => hi.mono fun _ he => he.trans (le_max_left _ _)⟩

theorem thin_zero (R : LocalRecipe U C) : R.Thin (fun _ => 0) :=
  ⟨0, Eventually.of_forall fun _ => killed_zero _⟩

theorem budget_zero (R : LocalRecipe U C) : R.Budget (fun _ => 0) :=
  ⟨0, Eventually.of_forall fun _ => Eventually.of_forall fun _ => by rw [Length.profile_zero_left]⟩

theorem moderate_zero (R : LocalRecipe U C) : R.Moderate (fun _ => 0) :=
  ⟨R.thin_zero,R.budget_zero⟩

section

variable {f : ∀ i, Mor (x i) (y i)} {g : ∀ i, Mor (y i) (z i)}

theorem Thin.extension (hx : R.Thin x) (hz : R.Thin z)
    (h : ∀ᶠ i in U.f, ExactA (f i) (g i)) : R.Thin y := by
  obtain ⟨s, hs, hx⟩ := hx.pos
  obtain ⟨t, ht, hz⟩ := hz.pos
  refine ⟨s+t, ?_⟩
  filter_upwards [h, hx, hz] with i h hx hz
  rw [R.depth_add]
  exact Killed.extension h (R.depth_nonneg i hs.le) (R.depth_nonneg i ht.le) hx hz

theorem Budget.extension (hx : R.Budget x) (hz : R.Budget z)
    (h : ∀ᶠ i in U.f, ExactA (f i) (g i)) : R.Budget y := by
  obtain ⟨s,hx⟩ := hx
  obtain ⟨t,hz⟩ := hz
  refine ⟨s+t, ?_⟩
  filter_upwards [h, hx, hz] with i h hx hz
  filter_upwards [hx, hz] with e hx hz
  exact ((evlen e).profile_zero_exact h).trans (add_le_add hx hz)

theorem Moderate.extension (hx : R.Moderate x) (hz : R.Moderate z)
    (h : ∀ᶠ i in U.f, ExactA (f i) (g i)) : R.Moderate y :=
  ⟨hx.1.extension hz.1 h, hx.2.extension hz.2 h⟩

theorem Thin.monic (hx : R.Thin y) (h : ∀ᶠ i in U.f, (f i).Monic) : R.Thin x := by
  obtain ⟨d,hx⟩ := hx
  exact ⟨d, hx.mp (h.mono fun _ a b => b.monic a)⟩

theorem Budget.monic (hx : R.Budget y) (h : ∀ᶠ i in U.f, (f i).Monic) : R.Budget x := by
  obtain ⟨b,hx⟩ := hx
  refine ⟨b, ?_⟩
  filter_upwards [h, hx] with i h hx
  filter_upwards [hx] with e hx
  exact ((evlen e).profile_monic h 0).trans hx

theorem Moderate.monic (hx : R.Moderate y) (h : ∀ᶠ i in U.f, (f i).Monic) : R.Moderate x :=
  ⟨hx.1.monic h,hx.2.monic h⟩

theorem Thin.epic (hx : R.Thin x) (h : ∀ᶠ i in U.f, (f i).Epic) : R.Thin y := by
  obtain ⟨d,hx⟩ := hx
  exact ⟨d, hx.mp (h.mono fun _ a b => b.epic a)⟩

theorem Budget.epic (hx : R.Budget x) (h : ∀ᶠ i in U.f, (f i).Epic) : R.Budget y := by
  obtain ⟨b,hx⟩ := hx
  refine ⟨b, ?_⟩
  filter_upwards [h, hx] with i h hx
  filter_upwards [hx] with e hx
  exact ((evlen e).profile_epic h 0).trans hx

theorem Moderate.epic (hx : R.Moderate x) (h : ∀ᶠ i in U.f, (f i).Epic) : R.Moderate y :=
  ⟨hx.1.epic h,hx.2.epic h⟩

end

theorem Thin.bip (hx : R.Thin x) (hy : R.Thin y) :
    R.Thin (fun i => bip (x i) (y i)) :=
  hx.extension hy (Eventually.of_forall fun i => (bip.short_inl (x i) (y i)).exact)

theorem Budget.bip (hx : R.Budget x) (hy : R.Budget y) :
    R.Budget (fun i => bip (x i) (y i)) :=
  hx.extension hy (Eventually.of_forall fun i => (bip.short_inl (x i) (y i)).exact)

theorem Moderate.bip (hx : R.Moderate x) (hy : R.Moderate y) :
    R.Moderate (fun i => bip (x i) (y i)) :=
  hx.extension hy (Eventually.of_forall fun i => (bip.short_inl (x i) (y i)).exact)

theorem Moderate.scaleBound (hx : R.Moderate x) :
    ∃ b, ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (x i) ≤ b := by
  obtain ⟨d,hd,h⟩ := hx.1.pos
  obtain ⟨b,hb⟩ := hx.2
  refine ⟨b * d, ?_⟩
  filter_upwards [h,hb] with i h hb
  filter_upwards [hb] with e he
  rw [R.scale_apply, div_le_iff₀ (R.positive i), mul_assoc, mul_comm d, ← R.depth_eq,
    ← (evlen e).h_killed h]
  apply ((evlen e).h_le_profile_mul (x i) (R.depth i d)).trans
  rw [max_eq_left (R.depth_nonneg i hd.le)]
  exact mul_le_mul_of_nonneg_right he (R.depth_nonneg i hd.le)

theorem Moderate.meanBound (hx : R.Moderate x) :
    ∃ b, ∀ᶠ i in U.f, R.mean i (x i) ≤ b := by
  obtain ⟨b,hb⟩ := hx.scaleBound
  exact ⟨b,hb.mono fun i => R.mean_le i (x i)⟩

variable (R)

/-- The recipe as a plan. -/
@[instance_reducible]
def plan : ULPlan U C where
  weight i := (R.mean i).en
  ok := R.Moderate
  ok_zero := R.moderate_zero
  ok_bip := Moderate.bip
  ok_monic _ h hy := hy.monic (Eventually.of_forall h)
  ok_epic _ h hx := hx.epic (Eventually.of_forall h)


@[simp] theorem plan_ok (x : ∀ i, C i) : R.plan.ok x ↔ R.Moderate x := .rfl

theorem plan_weight (i : I) : R.plan.weight i = (R.mean i).en := rfl

instance : R.plan.FiniteMass where
  ne_top x h := by
    obtain ⟨b,hb⟩ := Moderate.meanBound h
    rw [ULPlan.mass_ne_top_iff]
    exact ⟨ENNReal.ofReal b, ENNReal.ofReal_ne_top,
      hb.mono fun _ => ENNReal.ofReal_le_ofReal⟩

end OAI.NumberTheory.Langlands.LocalRecipe
