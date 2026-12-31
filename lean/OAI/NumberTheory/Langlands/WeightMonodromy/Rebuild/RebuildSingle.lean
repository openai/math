module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankAPI
public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.WeilKernel
import OAI.NumberTheory.Langlands.WD.EndClass
import OAI.NumberTheory.Langlands.WD.StringGrade
import OAI.NumberTheory.Langlands.WD.StringEnd
import OAI.NumberTheory.Langlands.WD.TopBasic
import OAI.NumberTheory.Langlands.FRep.FRepJordan
import OAI.NumberTheory.Langlands.Jordan.Nullity
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Separating primitive tests at positive degree
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild

open FRep WeilDegree

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable [PureFacts] [WD.PureTheory]
variable [IsAlgClosed k] {X Y : WD k W} {w : ℝ} {g : W}

open Jordan

omit [PureFacts] in
private lemma iso_model (hx : X.Pure w) {n : ℕ} (hn : X.r.dim ≤ n) :
    X.Iso (X.model n) :=
  WD.Iso.trans (WD.PureTheory.split hx) (X.iso_model X.N_pow_dim (X.N_pow_large hn))

private lemma top_nullity (hx : X.Pure w) (hg : 0 < deg g) (i : ℕ) (x : k) (b : ℕ)
    (hi : HasAllNorm x ((q W : ℝ) ^ ((w - i) / 2 * deg g))) :
    nullity ((X.top i).ρ g) x b = nullity (X.coinv.ρ g) x b := by
  let n := max X.r.dim (i + 1)
  have h : X.coinv.Iso (pi fun j : Fin n => X.top j) :=
    (iso_model hx (le_max_left _ _)).coinv.trans
      ((WD.coinv_pi _).trans (Iso.pi fun _ => WD.coinv_string _ _ _))
  rw [h.nullity, nullity_pi]
  symm
  let i' : Fin n := ⟨i, le_max_right X.r.dim (i+1)⟩
  refine Fintype.sum_eq_single i' fun j hj => nullity_of_notMem _ _ (fun hm => hj ?_) _
  have he := hi.unique (PureFacts.norm hx j hm)
  have hq : (1 : ℝ) < q W := by exact_mod_cast (one_lt_q (W := W))
  have hg' : (deg g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hv := mul_right_cancel₀ hg' ((Real.strictMono_rpow_of_base_gt_one hq).injective he)
  have hv' : (j.val : ℝ) = i := by linarith
  exact Fin.ext (show j.val = i by exact_mod_cast hv')

private lemma top_le (hx : X.Pure w) (hy : Y.Pure w) (hg : 0 < deg g) (i : ℕ) (x : k) (b : ℕ)
    (hle : nullity (Y.coinv.ρ g) x b ≤ nullity (X.coinv.ρ g) x b) :
    nullity ((Y.top i).ρ g) x b ≤ nullity ((X.top i).ρ g) x b := by
  by_cases hm : x ∈ (Y.top i).roots g
  · have hi := PureFacts.norm hy i hm
    rwa [top_nullity hy hg _ _ _ hi, top_nullity hx hg _ _ _ hi]
  · rw [nullity_of_notMem _ _ hm]; exact Nat.zero_le _

lemma bounded (hx : X.Pure w) (hy : Y.Pure w) {n : ℕ}
    (dx : ∀ i, (X.top i).dim ≤ n) (dy : ∀ i, (Y.top i).dim ≤ n)
    (ht : ∀ g, 0 < deg g → deg g ≤ n → ∀ x b,
      nullity (X.coinv.ρ g) x b = nullity (Y.coinv.ρ g) x b) :
    X.Iso Y := by
  refine (iso_model hx (le_max_left _ _)).trans ((WD.iso_model_of_top ?_ _).trans
    ((iso_model hy (le_max_right _ _)).symm))
  intro i
  apply weil_iso (X.openKer_top _) (Y.openKer_top _) (dx i) (dy i)
  intro g hg hn x b
  have h := ht g hg hn x b
  exact le_antisymm (top_le hy hx hg i x b h.le) (top_le hx hy hg i x b h.ge)

lemma rank (hx : X.Pure w) (hy : Y.Pure w) (hd : X.r.dim = Y.r.dim)
    (hg : 0 < deg g)
    (ht : ∀ x b,
      nullity (Y.coinv.ρ g) x b ≤ nullity (X.coinv.ρ g) x b ∧
      Y.coinv.dim - nullity (Y.coinv.ρ g) x b ≤ X.coinv.dim - nullity (X.coinv.ρ g) x b)
    (x : k) (b : ℕ) :
    nullity (X.coinv.ρ g) x b = nullity (Y.coinv.ρ g) x b := by
  classical
  have le (i : ℕ) : (Y.top i).dim ≤ (X.top i).dim := by
    rw [← (Y.top i).card_roots g, ← (X.top i).card_roots g]
    refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun a => ?_)
    have he := top_le hx hy hg i a (max (Y.top i).dim (X.top i).dim) (ht .. |>.1)
    unfold dim at he
    rw [nullity_eq_count_roots _ _ (le_max_left _ _),
      nullity_eq_count_roots _ _ (le_max_right _ _)] at he
    exact he
  have he : X.coinv.dim = Y.coinv.dim := by
    have ax := X.N_pow_large hd.le
    have ay := Y.N_pow_dim
    have hsum := (Y.sum_length_dim_top ay).trans (hd.symm.trans (X.sum_length_dim_top ax).symm)
    rw [← X.sum_dim_top ax, ← Y.sum_dim_top ay]
    have he := (Finset.sum_eq_sum_iff_of_le (fun (i : Fin Y.r.dim) _ =>
      Nat.mul_le_mul_left (i.val+1) (le i))).mp hsum
    exact Finset.sum_congr rfl fun i hi => Nat.eq_of_mul_eq_mul_left (by omega) (he i hi).symm
  have h := ht x b
  have hn : nullity (X.coinv.ρ g) x b ≤ X.coinv.dim := nullity_le_finrank _ _ _
  omega

end OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
