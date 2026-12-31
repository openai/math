module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Compare
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Operations on decks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {s : Side}

namespace SideDeck.Good

open Topology.Langlands

variable {D : SideDeck k b F s} (h : D.Good) (hF : F.SlotLaw)
  {A : Alphabet} {X Y : Shape K} {w : ℝ}
include h

theorem read_mono : Monotone (D.read (X := X) (A := A)) := by
  intro x y hxy
  rw [← inf_eq_left, ← h.read_inf, inf_eq_left.mpr hxy]

theorem read_bot_apply : D.read (⊥ : (F.slot X).Cut A) w = ⊥ :=
  congrFun h.read_bot w

theorem read_sup_apply (x y : (F.slot X).Cut A) :
    D.read (x ⊔ y) w = D.read x w ⊔ D.read y w :=
  congrFun (h.read_sup x y) w

theorem read_inf_apply (x y : (F.slot X).Cut A) :
    D.read (x ⊓ y) w = D.read x w ⊓ D.read y w :=
  congrFun (h.read_inf x y) w

include hF

theorem read_crop (m : Y.Starts X) (hw : (s.form X.thick).mass < w)
    (x : (F.slot X).Cut A) :
    D.read ((F.crop m).cut x) w = k.slot (b.r.tile A) w (s.form Y.thick) ⊓ D.read x w := by
  rw [← h.read_into m hw, hF.into_crop, h.read_inf_apply, h.read_into m hw, h.read_top]
  rw [Side.mass_form] at hw ⊢
  exact lt_of_le_of_lt (s.mass_mono m) hw

theorem read_bound (w : ℝ) :
    ∃ C, 0 ≤ C ∧ RankBound (fun x : (F.slot X).Cut A ↦ D.read x w) C := by
  rcases lt_or_ge (s.form X.thick).mass w with hw | hw
  · obtain ⟨C, hC, hc⟩ := s.mass_comp_sub X.side X.thick
    refine ⟨C * X.mass, mul_nonneg hC X.mass_nonneg, fun x y e ↦ ?_⟩
    rw [h.rk_read hw, h.rk_read hw, mul_assoc, mul_sub]
    rw [← Surface.len, ← Surface.len, hF.len_eq, hF.len_eq]
    exact hc _ _ (hF.occ_mono e) (hF.occ_le y)
  · refine ⟨0, le_rfl, fun x y _ ↦ ?_⟩
    dsimp only
    rw [(h.normal x).bot hw, (h.normal y).bot hw, zero_mul, sub_self]

theorem read_bound_lower (hw : (s.form X.thick).mass < w) :
    ∃ C, 0 ≤ C ∧ ∀ x y : (F.slot X).Cut A, x ≤ y →
      rk y - rk x ≤ C * (rk (D.read y w) - rk (D.read x w)) := by
  rcases (F.slot X).rank_spec with h0 | h1
  · refine ⟨0, le_rfl, fun x y _ ↦ ?_⟩
    rw [(F.slot X).trivial_cut h0 x, (F.slot X).trivial_cut h0 y, zero_mul, sub_self]
  obtain ⟨C, hC, hc⟩ := X.side.mass_comp_sub s X.thick
  refine ⟨_, div_nonneg hC X.mass_nonneg, fun x y e ↦ ?_⟩
  rw [h.rk_read hw, h.rk_read hw, div_mul_eq_mul_div]
  rw [le_div_iff₀' ((hF.slot_rank X).mp h1), mul_sub, ← Surface.len, ← Surface.len,
    hF.len_eq, hF.len_eq]
  exact hc _ _ (hF.occ_mono e) (hF.occ_le y)

theorem read_apply_le (hw : (s.form X.thick).mass < w)
    {x y : (F.slot X).Cut A} :
    D.read x w ≤ D.read y w ↔ x ≤ y := by
  refine ⟨fun e ↦ ?_, fun e ↦ h.read_mono e w⟩
  obtain ⟨_, -, hc⟩ := h.read_bound_lower hF (A := A) hw
  specialize hc (x ⊓ y) x inf_le_left
  rw [h.read_inf_apply, inf_eq_left.mpr e, sub_self, mul_zero, sub_nonpos] at hc
  exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left hc)

theorem read_le {x y : (F.slot X).Cut A} : D.read x ≤ D.read y ↔ x ≤ y := by
  obtain ⟨_, hw⟩ := exists_gt (s.form X.thick).mass
  exact ⟨fun e ↦ (h.read_apply_le hF hw).mp (e _), fun e ↦ h.read_mono e⟩

theorem read_apply_inj (hw : (s.form X.thick).mass < w)
    {x y : (F.slot X).Cut A} : D.read x w = D.read y w ↔ x = y := by
  rw [le_antisymm_iff, h.read_apply_le hF hw, h.read_apply_le hF hw, ← le_antisymm_iff]

theorem read_injective : Function.Injective (D.read (X := X) (A := A)) :=
  fun _ _ e ↦ le_antisymm ((h.read_le hF).mp e.le) ((h.read_le hF).mp e.ge)

theorem continuous_read_apply
    [MetricSpace ((F.slot X).Cut A)] [RankMetric ((F.slot X).Cut A)] (w : ℝ) :
    Continuous (fun x : (F.slot X).Cut A ↦ D.read x w) := by
  obtain ⟨C, hC, hc⟩ := h.read_bound hF (X := X) (A := A) w
  apply LipschitzWith.continuous (K := ⟨C, hC⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq,
    ← h.read_sup_apply, ← h.read_inf_apply]
  exact hc (inf_le_left.trans le_sup_left)

variable [LengthComplete R.G]

open scoped RankMetric

theorem read_iSup {ι : Sort*} (x : ι → (F.slot X).Cut A) :
    D.read (⨆ i, x i) = ⨆ i, D.read (x i) := by
  let := Ranked.metricSpace ((F.slot X).Cut A)
  funext w
  rw [iSup_apply]
  exact map_iSup_of_continuous (h.continuous_read_apply hF w) h.read_bot_apply
    h.read_sup_apply x

theorem read_iInf {ι : Type*} [Nonempty ι] (x : ι → (F.slot X).Cut A) :
    D.read (⨅ i, x i) = ⨅ i, D.read (x i) := by
  apply le_antisymm (le_iInf fun _ ↦ h.read_mono (iInf_le ..))
  intro w
  rw [iInf_apply]
  let := Ranked.metricSpace ((F.slot X).Cut A)
  apply ge_of_tendsto (((h.continuous_read_apply hF w).tendsto _).comp (tendsto_finset_inf x))
  refine Filter.Eventually.of_forall fun u ↦ ?_
  change _ ≤ D.read (u.inf x) w
  induction u using Finset.cons_induction with
  | empty =>
    rw [Finset.inf_empty]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (iInf_le _ i).trans (h.read_mono le_top w)
  | cons i s _ ih =>
    rw [Finset.inf_cons, h.read_inf_apply]
    exact le_inf (iInf_le _ i) ih

end SideDeck.Good
end OAI.NumberTheory.Langlands.GaloisReciprocity
