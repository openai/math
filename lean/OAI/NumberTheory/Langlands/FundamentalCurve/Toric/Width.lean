module

public import OAI.NumberTheory.Langlands.OC.Space
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Widths at the internal scale

We use additive rounding: any fixed finite number of additive real equalities
among widths hold after discretization, eventually along the coordinate scale.
This avoids accumulated rounding errors in binary-form identities.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter
open scoped Topology

variable (s : Scale)

private structure Round where
  f : s.ι → ℝ →ₗ[ℚ] ℝ
  one (i) : f i 1 = (s.K i : ℝ)
  integer (x : ℝ) : ∀ᶠ i in s.U, ∃ n : ℤ, f i x = n
  tends (x : ℝ) : Tendsto (fun i => f i x / s.K i) s.U (𝓝 x)

private lemma round_lim (x : ℝ) :
    Tendsto (fun i => (s.D i : ℝ) * ⌊x * s.D i⌋ / s.K i) s.U (𝓝 x) := by
  have hd : Tendsto (fun i => (s.D i : ℝ)) s.U atTop :=
    tendsto_natCast_atTop_atTop.comp s.grows
  have hp i : (0 : ℝ) < s.D i := by exact_mod_cast s.D_pos i
  have he i : (s.D i : ℝ) * ⌊x * s.D i⌋ / s.K i = (⌊x * s.D i⌋ : ℝ) / s.D i := by
    simp only [Scale.K, Nat.cast_pow]
    field_simp
  simp_rw [he]
  have hl : Tendsto (fun i => x - 1 / s.D i) s.U (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub (tendsto_const_nhds (x := (1 : ℝ))
      |>.div_atTop hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro i
    rw [le_div_iff₀ (hp i), sub_mul, div_mul_cancel₀ _ (hp i).ne']
    exact (Int.sub_one_lt_floor (x * s.D i)).le
  · exact fun i => (div_le_iff₀ (hp i)).mpr (Int.floor_le _)

private lemma round_integral (x : ℝ) (q : ℚ) :
    ∀ᶠ i in s.U, ∃ z : ℤ, q • ((s.D i : ℝ) * ⌊x * s.D i⌋) = z := by
  filter_upwards [s.dvd q.den q.den_pos] with i hi
  obtain ⟨c, hc⟩ := hi
  use q.num * c * ⌊x * s.D i⌋
  rw [Rat.smul_def, Rat.cast_def, hc]
  push_cast
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  field_simp

open Module in
private def rounding : Round s := by
  have h : LinearIndepOn ℚ id {(1 : ℝ)} := (linearIndepOn_singleton_iff _).mpr one_ne_zero
  let b := Basis.extend h
  let f (i : s.ι) := b.constr ℚ fun a => (s.D i : ℝ) * ⌊b a * s.D i⌋
  have hf (x : ℝ) :
      (∀ q : ℚ, ∀ᶠ i in s.U, ∃ z : ℤ, q • (f i x) = z) ∧
      Tendsto (fun i => f i x / s.K i) s.U (𝓝 x) := by
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      simp only [f, Basis.constr_basis]
      exact ⟨round_integral s _, round_lim ..⟩
    | zero =>
      simp
      exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy =>
      simp only [map_add, add_div]
      refine ⟨fun q => ?_, hx.2.add hy.2⟩
      filter_upwards [hx.1 q, hy.1 q] with i ⟨j, hj⟩ ⟨k, hk⟩
      exact ⟨j + k, by rw [smul_add, hj, hk, Int.cast_add]⟩
    | smul q _ _ hx =>
      simp only [map_smul, smul_smul]
      refine ⟨fun r => hx.1 _, ?_⟩
      simp_rw [Rat.smul_def, mul_div_assoc]
      exact hx.2.const_mul _
  refine ⟨f, fun i => ?_, fun x => ?_, fun x => (hf x).2⟩
  · have e : b ⟨1, Basis.subset_extend h rfl⟩ = 1 := Basis.extend_apply_self ..
    conv_lhs => rw [← e]
    simp only [f, Basis.constr_basis]
    simp [e, Scale.K, pow_two]
  · simpa using (hf x).1 1

/-- Width at internal index `i`. Negative widths become zero. -/
def wid (i : s.ι) (x : ℝ) : ℕ := ⌊(rounding s).f i (max x 0)⌋₊

lemma wid_zero (i : s.ι) : wid s i 0 = 0 := by simp [wid]

lemma wid_one (i : s.ι) : wid s i 1 = s.K i := by simp [wid, Round.one]

lemma wid_max_zero (x : ℝ) (i : s.ι) : wid s i (max x 0) = wid s i x := by
  simp [wid]

variable {x y : ℝ}

private lemma wid_eq (hx : 0 ≤ x) :
    ∀ᶠ i in s.U, (wid s i x : ℝ) = (rounding s).f i x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [wid_zero]
  filter_upwards [(rounding s).integer x,
    ((rounding s).tends x).eventually (lt_mem_nhds h)] with i ⟨z, hz⟩ hi
  have hpos : 0 < (s.K i : ℝ) := by exact_mod_cast s.K_pos i
  have hx' := (div_pos_iff_of_pos_right hpos).mp hi
  rw [wid, max_eq_left hx, hz]
  rw [hz] at hx'
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast hx'.le)
  simp

lemma wid_tends (hx : 0 ≤ x) :
    Tendsto (fun i => (wid s i x : ℝ) / s.K i) s.U (𝓝 x) :=
  ((rounding s).tends x).congr' (by
    filter_upwards [wid_eq s hx] with i h
    rw [h])

lemma wid_tends' (x : ℝ) :
    Tendsto (fun i => (wid s i x : ℝ) / s.K i) s.U (𝓝 (max x 0)) := by
  simpa only [wid_max_zero] using wid_tends s (le_max_right x 0)

lemma wid_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ i in s.U, wid s i (x + y) = wid s i x + wid s i y := by
  filter_upwards [wid_eq s hx, wid_eq s hy, wid_eq s (add_nonneg hx hy)] with i h k e
  exact_mod_cast (e.trans (by rw [map_add, ← h, ← k]) :
    (wid s i (x + y) : ℝ) = wid s i x + wid s i y)

lemma wid_lt (hx : 0 ≤ x) (h : x < y) : ∀ᶠ i in s.U, wid s i x < wid s i y := by
  filter_upwards [(wid_tends s hx).eventually_lt (wid_tends s (hx.trans h.le)) h] with i hi
  have hp : 0 < (s.K i : ℝ) := by exact_mod_cast s.K_pos i
  exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp hi

lemma wid_le (h : x ≤ y) : ∀ᶠ i in s.U, wid s i x ≤ wid s i y := by
  rcases le_total x 0 with hx | hx
  · simp [← wid_max_zero s x, max_eq_right hx, wid_zero]
  rcases h.eq_or_lt with rfl | h
  · exact .of_forall fun _ => le_rfl
  · exact (wid_lt s hx h).mono fun _ z => z.le

lemma wid_nonpos (h : x ≤ 0) (i : s.ι) : wid s i x = 0 := by
  rw [← wid_max_zero s x, max_eq_right h, wid_zero]

lemma wid_sub (x : ℝ) (hy : 0 ≤ y) :
    ∀ᶠ i in s.U, wid s i x - wid s i y = wid s i (x - y) := by
  rcases le_total x y with h | h
  · filter_upwards [wid_le s h] with i hi
    rw [Nat.sub_eq_zero_of_le hi, wid_nonpos s (sub_nonpos.mpr h)]
  · filter_upwards [wid_add s (sub_nonneg.mpr h) hy] with i hi
    rw [sub_add_cancel] at hi
    omega

lemma wid_min (x y : ℝ) :
    ∀ᶠ i in s.U, wid s i (min x y) = min (wid s i x) (wid s i y) := by
  rcases le_total x y with h | h
  · filter_upwards [wid_le s h] with i hi
    rw [min_eq_left h, min_eq_left hi]
  · filter_upwards [wid_le s h] with i hi
    rw [min_eq_right h, min_eq_right hi]

lemma wid_mul_nat (hx : 0 ≤ x) (n : ℕ) :
    ∀ᶠ i in s.U, wid s i (n * x) = n * wid s i x := by
  induction n with
  | zero => simp [wid_zero]
  | succ n ih =>
    filter_upwards [wid_add s (mul_nonneg (Nat.cast_nonneg n) hx) hx, ih] with i e h
    rw [Nat.cast_succ, add_mul, one_mul, e, h, Nat.succ_mul]

lemma wid_nat (n : ℕ) : ∀ᶠ i in s.U, wid s i n = n * s.K i := by
  simpa [wid_one] using wid_mul_nat s zero_le_one n

/-- The basic horizontal coordinate space. -/
abbrev line (x : ℝ) : Space s where
  grade := 1
  basis i := Fin (wid s i x)
  bound := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, ?_⟩
    filter_upwards [wid_le s hn.le, wid_nat s n] with i h e
    rw [e] at h
    simpa

lemma line_rank (x : ℝ) : (line s x).rank = max x 0 := by
  simp only [Space.rank, line, Scale.lim, Fintype.card_fin, pow_one]
  exact (wid_tends' s x).limUnder_eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
