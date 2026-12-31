module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# The Herbrand profile of a family of contacts

An elementary analytic construction used here with the contacts in
a finite extension.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

/-- A real number clipped at a contact. -/
@[expose] def clip (x : ℝ) (c : WithTop ℝ) : ℝ :=
  c.recTopCoe x (min x)

@[simp] lemma clip_top (x : ℝ) : clip x ⊤ = x := rfl

@[simp] lemma clip_coe (x c : ℝ) : clip x c = min x c := rfl

lemma coe_clip (x : ℝ) (c : WithTop ℝ) :
    (clip x c : WithTop ℝ) = min (x : WithTop ℝ) c := by
  cases c <;> simp

lemma clip_mono {x y : ℝ} {c d : WithTop ℝ} (h : x ≤ y) (h' : c ≤ d) :
    clip x c ≤ clip y d := by
  rw [← WithTop.coe_le_coe, coe_clip, coe_clip]
  exact min_le_min (WithTop.coe_le_coe.mpr h) h'

lemma continuous_clip (c : WithTop ℝ) : Continuous fun x ↦ clip x c := by
  cases c with
  | top => exact continuous_id
  | coe => exact continuous_id.min continuous_const

variable {ι : Type*}

/-- The profile for ramification index `e` and contact family `c`
(in base field units). Defined on negative inputs by the identity. -/
@[expose] def profile (e : ℝ) (c : ι → WithTop ℝ) (x : ℝ) : ℝ :=
  min x 0 + ∑ᶠ i, (clip ((max x 0 + 1) / e) (c i) - clip (1 / e) (c i))

lemma profile_of_nonpos (e : ℝ) (c : ι → WithTop ℝ) {x : ℝ} (hx : x ≤ 0) :
    profile e c x = x := by
  simp [profile, min_eq_left hx, max_eq_right hx]

lemma continuous_profile [Finite ι] (e : ℝ) (c : ι → WithTop ℝ) :
    Continuous (profile e c) := by
  cases nonempty_fintype ι
  unfold profile
  simp_rw [finsum_eq_sum_of_fintype]
  refine (continuous_id.min continuous_const).add (continuous_finsetSum _ fun i _ ↦ ?_)
  have h : Continuous fun x : ℝ ↦ (max x 0 + 1) / e := by
    simp_rw [div_eq_mul_inv]
    exact ((continuous_id.max continuous_const).add continuous_const).mul continuous_const
  exact ((continuous_clip _).comp h).sub continuous_const

variable [Finite ι] {e : ℝ} {c : ι → WithTop ℝ}

theorem profile_slope_ge (he : 0 < e) (hc : ∃ i, c i = ⊤)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / e ≤ profile e c y - profile e c x := by
  cases nonempty_fintype ι
  obtain ⟨j, hj⟩ := hc
  simp only [profile, min_eq_right hx, min_eq_right (hx.trans hxy),
    max_eq_left hx, max_eq_left (hx.trans hxy), zero_add,
    finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  have h : (y - x) / e = clip ((y + 1) / e) (c j) - clip ((x + 1) / e) (c j) := by
    rw [hj, clip_top, clip_top, ← sub_div, add_sub_add_right_eq_sub]
  rw [h]
  exact Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (clip_mono
    (div_le_div_of_nonneg_right (by linarith) he.le) le_rfl)) (Finset.mem_univ j)

theorem profile_ge (he : 0 < e) (hc : ∃ i, c i = ⊤) {x : ℝ} (hx : 0 ≤ x) :
    x / e ≤ profile e c x := by
  simpa [profile_of_nonpos e c le_rfl] using profile_slope_ge he hc le_rfl hx

theorem profile_strictMono (he : 0 < e) (hc : ∃ i, c i = ⊤) :
    StrictMono (profile e c) := by
  intro x y h
  rcases le_or_gt 0 x with hx | hx
  · exact sub_pos.mp ((div_pos (sub_pos.mpr h) he).trans_le (profile_slope_ge he hc hx h.le))
  rw [profile_of_nonpos e c hx.le]
  rcases le_total y 0 with hy | hy
  · rwa [profile_of_nonpos e c hy]
  exact hx.trans_le ((div_nonneg hy he.le).trans (profile_ge he hc hy))

theorem profile_surjective (he : 0 < e) (hc : ∃ i, c i = ⊤) :
    Function.Surjective (profile e c) := by
  intro x
  rcases le_total x 0 with hx | hx
  · exact ⟨x, profile_of_nonpos _ _ hx⟩
  apply intermediate_value_univ 0 (x * e) (continuous_profile e c)
  rw [profile_of_nonpos e c le_rfl]
  exact ⟨hx, by simpa [he.ne'] using profile_ge he hc (mul_nonneg hx he.le)⟩

end OAI.NumberTheory.Langlands.Ram
