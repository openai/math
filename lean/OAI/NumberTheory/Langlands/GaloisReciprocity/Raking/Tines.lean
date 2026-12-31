module

public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.Combinatorics.Langlands.GapSup

/-!
# Raking with far slots

Abstract lattice part of the transverse-seam argument. In each axis
far negative translates have asymptotically trivial overlap with any
fitting fixed slot. Interference with a rectangle therefore forces a
piece in *all* far translates in the other axis, impossible by iterating
the same asymptotic law there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open Filter
open scoped Topology NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

/-- A family of slot kernels. -/
structure Teeth (l : Filter (TimeGroup G)) (w s : ℝ) (K : Profile G → L) : Prop where
  anti : Antitone K
  width : gap (⊤ : L) ⊥ = s * w
  codim (F) (hf : F.mass ≤ w) : gap ⊤ (K F) = s * F.mass
  far (F H : Profile G) (h : F.mass + H.mass ≤ w) :
    Tendsto (fun t => gap ⊤ (K F ⊔ K (H.right t))) l (𝓝 0)

theorem trim (F : Profile G) {m : ℝ} (hm : 0 ≤ m) (hf : m ≤ F.mass) :
    ∃ G ≤ F, G.mass = m := by
  rcases hf.eq_or_lt with rfl | h
  · exact ⟨F, le_rfl, rfl⟩
  have hp := hm.trans_lt h
  let c : ℝ≥0 := ⟨_, div_nonneg hm hp.le⟩
  refine ⟨c • F, fun x => ?_, ?_⟩
  · exact mul_le_of_le_one_left (F.nonneg_apply x) ((div_le_one hp).mpr hf)
  · rw [Profile.mass_smul]; exact div_mul_cancel₀ _ hp.ne'

private theorem residual {u v z : L} (hu : z ≤ u) (hv : z ≤ v)
    (h : gap ⊤ u + gap ⊤ v = gap ⊤ z) :
    gap (u ⊓ v) z = gap ⊤ (u ⊔ v) := by
  rw [gap, inf_eq_right.mpr (le_inf hu hv)]
  simp only [gap, top_inf_eq] at h ⊢
  linarith [rk_sup_add_rk_inf u v]

variable {l : Filter (TimeGroup G)}
namespace Teeth

open Combinatorics.Langlands

variable {w s : ℝ} {K : Profile G → L} (H : Teeth l w s K)
include H

private theorem combine (F J) (h : F.mass + J.mass ≤ w) (x : L) :
    gap x (K (F + J)) ≤ gap x (K F) + gap x (K J) + gap ⊤ (K F ⊔ K J) := by
  refine (gap_triangle x (K F ⊓ K J) _).trans
    (add_le_add (gap_inf₂_right x _ _) (residual (H.anti le_self_add)
      (H.anti le_add_self) ?_).le)
  rw [H.codim F ((le_add_of_nonneg_right J.mass_nonneg).trans h),
    H.codim J ((le_add_of_nonneg_left F.mass_nonneg).trans h),
    H.codim (F + J) (by simpa), Profile.mass_add, mul_add]

variable [l.NeBot]
private theorem spend (x : L) (J : Profile G)
    (h : Tendsto (fun t => gap x (K (J.right t))) l (𝓝 0))
    (n : ℕ) (F : Profile G) (he : F.mass + n * J.mass = w) :
    gap x ⊥ ≤ gap x (K F) := by
  induction n generalizing F with
  | zero =>
    have hf : F.mass = w := by simpa using he
    have hh : gap ⊤ (K F) = gap (⊤ : L) ⊥ := by rw [H.codim F hf.le, hf, H.width]
    simp only [gap, top_inf_eq, sub_right_inj] at hh
    rw [← eq_of_le_of_rk_ge bot_le hh.le]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    have hj : F.mass + J.mass ≤ w := by
      linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) J.mass_nonneg]
    have ht := (h.const_add (gap x (K F))).add (H.far F J hj)
    rw [add_zero, add_zero] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun t => ?_)
    exact (ih _ (by rw [Profile.mass_add, Profile.mass_right]; linarith)).trans
      (H.combine F (J.right t) (by simpa) x)

/-- A far family separates quantitatively. -/
theorem separate (hw : 0 ≤ w) (x : L) (J : Profile G) (hj : 0 < J.mass)
    (h : Tendsto (fun t => gap x (K (J.right t))) l (𝓝 0)) :
    x = ⊥ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w / J.mass)
  have hp : (0 : ℝ) < n := (div_nonneg hw hj.le).trans_lt hn
  have hm : w / n ≤ J.mass := by
    rw [div_le_iff₀ hp, mul_comm, ← div_le_iff₀ hj]
    exact hn.le
  obtain ⟨I, hi, he⟩ := trim J (div_nonneg hw hp.le) hm
  have hi' : Tendsto (fun t => gap x (K (I.right t))) l (𝓝 0) :=
    squeeze_zero (fun _ => gap_nonneg ..)
      (fun _ => by apply gap_anti_right; apply H.anti; exact fun _ => hi _) h
  have hz := H.spend x I hi' n 0 (by rw [Profile.mass_zero, he, zero_add, mul_div_cancel₀ _ hp.ne'])
  have ht : ⊤ ≤ K 0 := gap_eq_zero.mp (by rw [H.codim 0 (by simpa), Profile.mass_zero, mul_zero])
  rw [gap_eq_zero.mpr (le_top.trans ht)] at hz
  exact le_bot_iff.mp (gap_eq_zero.mp (hz.antisymm (gap_nonneg ..)))

end Teeth

/-- The two axes in one lattice. -/
structure Tines (l : Filter (TimeGroup G)) (d e s : ℝ) (K N : Profile G → L) : Prop where
  left : Teeth l d (s * e) K
  right : Teeth l e (s * d) N
  cross (F J) (hf : F.mass ≤ d) (hj : J.mass ≤ e) :
    gap ⊤ (K F ⊔ N J) = s * F.mass * J.mass

namespace Tines

variable {d e s : ℝ} {K N : Profile G → L} (T : Tines l d e s K N)
include T

theorem flip : Tines l e d s N K where
  left := T.right
  right := T.left
  cross J F hj hf := by rw [sup_comm, T.cross F J hf hj, mul_right_comm]

private theorem leak (D : L) (F H J : Profile G)
    (hd : F.mass + H.mass = d) (he : J.mass ≤ e)
    (hr : D ≤ K H ⊔ N J) :
    gap (D ⊓ K F) (N J) ≤ gap ⊤ (K F ⊔ K H) := by
  have hf : F.mass ≤ d := (le_add_of_nonneg_right H.mass_nonneg).trans_eq hd
  have hh : H.mass ≤ d := (le_add_of_nonneg_left F.mass_nonneg).trans_eq hd
  have h : D ⊓ K F ≤ (K H ⊔ N J) ⊓ (K F ⊔ N J) := inf_le_inf hr le_sup_left
  refine (gap_mono_left h _).trans ?_
  rw [residual le_sup_right le_sup_right]
  · exact gap_anti_right
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left)) _
  · rw [T.cross F J hf he, T.cross H J hh he, T.right.codim J he, ← hd]
    ring

/-- Transversality from all translates of one rectangle. -/
theorem rake [l.NeBot] (D : L) (F H J : Profile G)
    (hd : F.mass + H.mass = d) (hj : 0 < J.mass) (he : J.mass ≤ e)
    (hr : ∀ z, D ≤ K (H.right z) ⊔ N (J.right z)) :
    D ⊓ K F = ⊥ := by
  apply T.right.separate (hj.le.trans he) _ J hj
  exact squeeze_zero (fun _ => gap_nonneg ..)
    (fun _ => T.leak D F _ _ (by simpa) (by simpa) (hr _)) (T.left.far F H hd.le)

end Tines
end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking
