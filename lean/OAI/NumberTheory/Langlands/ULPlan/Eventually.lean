module

public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passage of `∀ᶠ` properties to a measured ultralimit

Suffices to test subobject comparison and equality of arrows, characterized exactly by
convergence of the corresponding gap or rank to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable (X Y Z : P.cat)

theorem sub_le_iff (s t : ∀ i, Sb (X.rep i)) :
    P.sub X s ≤ P.sub X t ↔
      Tendsto (fun i => (P.weight i).eGap (s i) (t i)) U.f (𝓝 0) := by
  rw [← (elen_faithful P.cat).eGap_eq_zero]
  exact ⟨fun h => h ▸ P.transfers.eGap X s t, tendsto_nhds_unique (P.transfers.eGap X s t)⟩

theorem sub_mono_ae {s t : ∀ i, Sb (X.rep i)}
    (h : ∀ᶠ i in U.f, s i ≤ t i) : P.sub X s ≤ P.sub X t :=
  (P.sub_le_iff X s t).mpr (tendsto_const_nhds.congr' <|
    h.mono fun i hi => ((P.weight i).eGap_of_le hi).symm)

theorem sub_congr_ae {s t : ∀ i, Sb (X.rep i)}
    (h : ∀ᶠ i in U.f, s i = t i) : P.sub X s = P.sub X t :=
  le_antisymm (P.sub_mono_ae X (h.mono fun _ => Eq.le)) (P.sub_mono_ae X (h.mono fun _ => Eq.ge))

theorem map_zero_iff (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y f = 0 ↔ Tendsto (fun i => (P.weight i).rk (f i)) U.f (𝓝 0) := by
  rw [← (elen_faithful P.cat).rk_eq_zero]
  exact ⟨fun h => h ▸ P.transfers.rk X Y f, tendsto_nhds_unique (P.transfers.rk X Y f)⟩

theorem map_eq_iff (f g : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y f = P.map X Y g ↔
      Tendsto (fun i => (P.weight i).rk (f i - g i)) U.f (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, map_zero_iff]

variable {f g : ∀ i, Mor (X.rep i) (Y.rep i)}

theorem map_congr_ae (h : ∀ᶠ i in U.f, f i = g i) : P.map X Y f = P.map X Y g := by
  rw [map_eq_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]

theorem map_monic (h : ∀ᶠ i in U.f, (f i).Monic) : (P.map X Y f).Monic := by
  rw [Mor.monic_iff_ker, ← sub_ker, ← P.sub_bot X]
  exact P.sub_congr_ae X (h.mono fun _ => Mor.monic_iff_ker.mp)

theorem map_epic (h : ∀ᶠ i in U.f, (f i).Epic) : (P.map X Y f).Epic := by
  rw [Mor.epic_iff_range, ← sub_range, ← P.sub_top Y]
  exact P.sub_congr_ae Y (h.mono fun _ => Mor.epic_iff_range.mp)

theorem map_isIso (h : ∀ᶠ i in U.f, (f i).IsIso) : (P.map X Y f).IsIso :=
  (P.map_monic X Y (h.mono fun _ hi => hi.monic)).isIso
    (P.map_epic X Y (h.mono fun _ hi => hi.epic))

theorem map_exact {k : ∀ i, Mor (Y.rep i) (Z.rep i)}
    (h : ∀ᶠ i in U.f, ExactA (f i) (k i)) :
    ExactA (P.map X Y f) (P.map Y Z k) := by
  rw [ExactA.iff_range, ← sub_range, ← sub_ker]
  exact P.sub_congr_ae Y (h.mono fun _ => ExactA.iff_range.mp)

theorem map_short {k : ∀ i, Mor (Y.rep i) (Z.rep i)}
    (h : ∀ᶠ i in U.f, ShortExactA (f i) (k i)) :
    ShortExactA (P.map X Y f) (P.map Y Z k) :=
  ⟨P.map_monic X Y (h.mono fun _ hi => hi.monic),
    P.map_exact X Y Z (h.mono fun _ hi => hi.exact),
    P.map_epic Y Z (h.mono fun _ hi => hi.epic)⟩

theorem map_sends {s : ∀ i, Sb (X.rep i)} {t : ∀ i, Sb (Y.rep i)}
    (h : ∀ᶠ i in U.f, (f i).Sends (s i) (t i)) :
    (P.map X Y f).Sends (P.sub X s) (P.sub Y t) := by
  rw [Mor.sends_iff_pull, ← sub_pull]
  exact P.sub_mono_ae X (h.mono fun _ => Mor.sends_iff_pull.mp)

end OAI.NumberTheory.Langlands.ULPlan
