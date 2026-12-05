module
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import OAI.Yamabe.Boundary.JetCylinder
public import OAI.Yamabe.Sobolev.Order

namespace OAI

/-! Elementary lemmas on the seam neighborhood and regularity order. -/

namespace Yamabe.Boundary.Jet.NormalDerivatives
public section
open Manifolds Set Filter Topology

variable {s : Side} {P : TorusCylinder → Prop}

lemma nb_of_seam (h : ∀ y, ∀ᶠ z in 𝓝[slab s] (0,y), P z) :
    ∀ᶠ z in nb s, P z := by
  have h' := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t y => (t,y) ∈ slab s → P (t,y))
    (fun y _ => eventually_nhdsWithin_iff.mp (h y))
  rw [eventually_nb, eventually_nhdsWithin_iff]
  exact h'.mono fun t ht hs y => ht y trivial ⟨hs,trivial⟩

lemma eventually_eventually_nb (h : ∀ᶠ z in nb s, P z) :
    ∀ᶠ z in nb s, ∀ᶠ w in 𝓝[slab s] z, P w :=
  nb_of_seam fun y => eventually_eventually_nhdsWithin.mpr
    (h.filter_mono (nhdsWithin_le_nb s y))

lemma slab_both : slab .both = univ := by simp [slab, times]

lemma nb_of_seam_both (h : ∀ y, ∀ᶠ z in 𝓝 (0,y), P z) :
    ∀ᶠ z in nb .both, P z :=
  nb_of_seam fun y => (h y).filter_mono nhdsWithin_le_nhds

lemma uniqueDiffOn_times (s : Side) : UniqueDiffOn ℝ (times s) := by
  cases s
  · exact uniqueDiffOn_Iic _
  · exact uniqueDiffOn_Ici _
  · exact uniqueDiffOn_univ

open Sobolev

lemma three_le (m : ℕ) [HighOrder m] : 3 ≤ m :=
  le_trans (by decide : 3 ≤ 16) (high_order m)

lemma half_add_one_lt (m : ℕ) [HighOrder m] :
    (Fintype.card (Fin 4) : ℝ) / 2 + ((1 : ℕ) : ℝ) < m := by
  rw [Fintype.card_fin]
  exact lt_of_lt_of_le (by norm_num : ((4 : ℕ) : ℝ) / 2 + ((1 : ℕ) : ℝ) < (16 : ℕ))
    (Nat.cast_le.mpr (high_order m))

lemma half_lt (m : ℕ) [HighOrder m] :
    (Fintype.card (Fin 4) : ℝ) / 2 < m :=
  lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) (half_add_one_lt m)

end
end Yamabe.Boundary.Jet.NormalDerivatives

end OAI
