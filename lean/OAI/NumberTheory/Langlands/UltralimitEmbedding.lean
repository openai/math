module

public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.Length.EGap

/-!
# Ultralimits embed into unlimited ultralimits

Fully faithful exact embedding `P.up` from any plan's ultralimit to
the ultralimit with same weights but all sequences admitted.
E.g. `(U.ranked C).up` to `(U.unbounded C).cat`.
Also: vanishing criteria including the unbounded case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]

namespace ULPlan

variable (P : ULPlan U C)

local notation "H" => U.huge P.weight

theorem pass_huge : P.Pass (H) P.eval :=
  P.pass_reindex (.id U) _ (fun _ => rfl) (fun _ _ => trivial)

variable [Serre.Available.{max u v}]

@[instance_reducible] def up : AF P.cat (H).cat :=
  P.send (H) P.eval P.pass_huge

theorem up_faithful : P.up.Faithful := P.send_faithful ..
theorem up_exact : P.up.Exact := P.send_exact ..

theorem elen_up (X : P.cat) : elen (H).cat (P.up X) = elen P.cat X := rfl

theorem rep_up (X : P.cat) : (P.up X).rep = X.rep := rfl

theorem up_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.up.map (P.map X Y f) = (H).map (P.up X) (P.up Y) f :=
  P.send_eval_map (fun i => i) (H) P.pass_huge X Y f

theorem up_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    P.up.sub (P.sub X s) = (H).sub (P.up X) s :=
  P.send_eval_sub (fun i => i) (H) P.pass_huge X s

theorem up_sub_surjective (X : P.cat) : Function.Surjective (P.up.sub (X := X)) := by
  intro S
  obtain ⟨s, rfl⟩ := (H).sub_surjective _ S
  exact ⟨P.sub X s, P.up_sub X s⟩

theorem up_full : P.up.Full :=
  P.up_faithful.full_of_sub_surjective P.up_sub_surjective

theorem map_eq_zero_iff (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y f = 0 ↔ Tendsto (fun i => (P.weight i).rk (f i)) U.f (𝓝 0) := by
  rw [← (elen_faithful P.cat).rk_eq_zero]
  exact ⟨fun h => h ▸ P.transfers.rk X Y f, tendsto_nhds_unique (P.transfers.rk X Y f)⟩

theorem map_eq_zero_iff_real (m : ∀ i, Length (C i) ℝ) (h : ∀ i, P.weight i = (m i).en)
    (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y f = 0 ↔ Tendsto (fun i => (m i).rk (f i)) U.f (𝓝 0) := by
  rw [P.map_eq_zero_iff]
  simp only [h, Length.en_rk]
  constructor
  · intro H'
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Length.rk_nonneg ..),
      ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H'
  · intro H'
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp H'

end ULPlan

namespace UFrame

variable (U C) [∀ i, Measured (C i)]

abbrev unbounded : ULPlan U C := U.huge (fun i => (len (C i)).en)

variable [Serre.Available.{max u v}]

theorem unbounded_map_eq_zero_iff (X Y : (U.unbounded C).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (U.unbounded C).map X Y f = 0 ↔ Tendsto (fun i => (len (C i)).rk (f i)) U.f (𝓝 0) :=
  (U.unbounded C).map_eq_zero_iff_real _ (fun _ => rfl) X Y f

end UFrame
end OAI.NumberTheory.Langlands
