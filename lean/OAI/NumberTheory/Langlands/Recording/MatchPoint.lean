module

public import OAI.NumberTheory.Langlands.Recording.MatchBit
import OAI.NumberTheory.Langlands.Recording.Room.MatchPeel
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ShiftCost

/-! Cost of a shear acting only at one left position. -/

namespace OAI.NumberTheory.Langlands.Recording.matchMotion

open CategoryTheory.Langlands

open scoped Ac
open Equiv bipro

attribute [local instance_reducible] Room.slot Room.twice

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {S I : Type} [Finite S] (X : S → C) {Y : C}

lemma bySector_small (f : S → Mor Y Y) {ε : ℝ}
    (h : ∀ s, (len C).rk (f s - aid _) ≤ ε * len C Y) :
    (len C).rk (bySector X f - aid _) ≤ ε * len C (bipro X ⊗ₒ Y) := by
  have he : bySector X f - aid _ = bySector X (fun s => f s - aid _) := by
    refine sector_ext_out X fun s => ?_
    rw [Mor.seq_sub, incl_bySector, incl_bySector, tMap_sub, Mor.seq_aid]
  let := Fintype.ofFinite S
  rw [he, bySector, (len C).rk_epic_seq (IsoA.hom_epic _),
    (len C).rk_seq_monic _ (IsoA.inv_monic _), Length.rk_bipro_map,
    len_tObj, Length.apply_bipro, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [rk_tensor_map, Length.rk_aid, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h s) ((len C).nonneg _)

variable [Finite I] (p : S → Perm I) (i : I)

omit [Abel C] [Measured C] [TensorMeasured C] in
lemma matched_point (A : Room I C) (f : A.End) (h : ∀ k, k ≠ i → ∀ j, f k j = aid _) :
    matched X p f = bySector X (fun s => A.scan f i (p s i)) :=
  congrArg _ (funext fun _ => A.slotMap_scan _ _ _ (fun k hk => h k hk _))

omit [Abel C] [Measured C] [TensorMeasured C] [Finite I] in
lemma bySector_point [Fintype I] (f : I → Mor Y Y) :
    bySector X (fun s => f (p s i)) = ∑ j, event X p i j ⊗ₐ f j := by
  refine sector_ext_out X fun s => ?_
  rw [incl_bySector, Mor.seq_sum, Finset.sum_eq_single (p s i)]
  · simp [← tMap_seq, event]
  · intro j _ hj
    simp [← tMap_seq, event, hj.symm]
  · simp

omit [Finite I] in
lemma small_shear (A : Room I C) (f : A.End) (j : I) {ε : ℝ}
    (he : 0 ≤ ε) (h : (len C).rk (f i j) ≤ ε * len C (A.pair i j)) :
    (len C).rk (A.shear f i j - aid _) ≤ ε * len C (A.twice.pair i j) := by
  erw [Room.shear, add_sub_cancel_left]
  apply ((len C).rk_seq_le_right ..).trans
  apply (((len C).rk_seq_le_left ..).trans h).trans
  apply mul_le_mul_of_nonneg_left _ he
  rw [Room.twice, Room.pair, Room.pair, len_tObj, len_tObj, Length.bip]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ((len C).nonneg _)) ((len C).nonneg _)

omit [Abel C] [Measured C] [TensorMeasured C] in
public lemma shear_seq (A : Room I C) (f g : A.End) :
    matched X p (A.shear f) ≫ₐ matched X p (A.shear g) =
      matched X p (A.shear (fun k j => f k j + g k j)) := by
  simp_rw [← matched_seq, shear_add]

omit [Abel C] [Measured C] [TensorMeasured C] in
public lemma shear_inv (A : Room I C) (f : A.End) :
    (iso X p (shear_auto A f)).inv = matched X p (A.shear (fun k j => -f k j)) := by
  rw [← (iso X p (shear_auto A f)).hom_isIso.cancel_left, IsoA.hom_inv, iso_hom,
    shear_seq, ← matched_aid X p]
  exact congrArg (matched X p) (funext fun k => funext fun j =>
    (shear_zero_at A _ k j (by simp)).symm)

variable [LengthComplete C] {X} (F : Score (Sb (bipro X))) {K ε : ℝ} (A : Room I C)

lemma shear_loss (h : EventLoss F p K) (f : A.End)
    (hs : ∀ k, k ≠ i → ∀ j, f k j = 0) (t : ℝ) :
    (matched X p (A.shear f)).Sends ((F.cylinder _).ge (t+K)) ((F.cylinder _).ge t) := by
  let := Fintype.ofFinite I
  rw [matched_point _ _ i _ _ (fun k hk j => shear_zero_at A _ k j (hs k hk j)),
    bySector_point]
  intro x hx
  rw [Mor.sum_apply]
  exact Sb.sum_mem _ fun j _ => (h i j t).cylinder _ hx

public lemma point_cost (hk : 0 ≤ K) (h : EventLoss F p K) (he : 0 ≤ ε) (f : A.End)
    (hs : ∀ k, k ≠ i → ∀ j, f k j = 0)
    (hr : ∀ j, (len C).rk (f i j) ≤ ε * len C (A.pair i j)) :
    (matchMotion p F).shear A f ^ 2 ≤ 2 * K ^ 2 * ε := by
  rw [Motion.shear, cost_eq _ _ (shear_auto A f)]
  apply IsoA.nd2_shift _ _ hk _ _ he
  · rw [iso_hom, matched_point _ _ i _ _ (fun k hk j => shear_zero_at A _ k j (hs k hk j))]
    exact bySector_small X _ (fun s =>
      A.twice.scan_small _ i (p s i) (small_shear i A f _ he (hr _)))
  · exact shear_loss p i F A h f hs
  · rw [shear_inv]
    exact shear_loss p i F A h _ (fun k hk j => by simp [hs k hk j])

end OAI.NumberTheory.Langlands.Recording.matchMotion
