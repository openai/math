module

public import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.BT.Limit.Rep.LimitAnchor
import OAI.NumberTheory.Langlands.BT.LimitComplete

/-!
# Lifting LMS operations to limits

Lemmas local to a single operation, assuming suitable row limits. See
`LimitBasic` for specializations.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.LimitLift
open Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D]
  {a b : ∀ i, Row (C i)} {A B : Row D}
  {T : LMS D}

section

variable {t : Bool} {S : ∀ i, LMS (C i) t}
    {x : ∀ i, S i (a i)} {y : ∀ i, S i (b i)} {p : T A} {q : T B}
    {L : BT.Limit u (fun i => S i (a i)) (T A)}
    {K : BT.Limit u (fun i => S i (b i)) (T B)}

theorem strong_act (e : A.Iso B) (hx : L.Strong x p)
    (hy : K.Rep y (T.act e p)) (h : ∀ᶠ i in u, ∃ f, (S i).act f (x i) = y i) :
    K.Strong y (T.act e p) := by
  rw [hy.strong_iff, ← T.act_zero e, T.dist_act]
  refine (hx.rep.strong_iff.mp hx).congr' ?_
  filter_upwards [h] with i hi
  obtain ⟨f, hf⟩ := hi
  rw [← hf, ← (S i).act_zero f, (S i).dist_act]

theorem tail_sum (F : LMS D t) (h : A.Same B) (x : F A) (y : F B) (s : ℝ) :
    h.sum.dim * tail₂ (F.sum h x y) 0 s ^ 2 =
      A.dim * tail₂ x 0 s ^ 2 + B.dim * tail₂ y 0 s ^ 2 := by
  rw [← F.sum_zero_zero h]
  simp only [tail₂_sq, ← F.sum_shift, mul_add, F.sqGap_sum]
  exact add_add_add_comm ..

theorem tail_sum_le (F : LMS D t) (h : A.Same B) (x : F A) (y : F B) (s : ℝ) :
    tail₂ (F.sum h x y) 0 s ≤ max (tail₂ x 0 s) (tail₂ y 0 s) := by
  apply le_of_sq_le_sq _ (le_max_of_le_left (tail₂_nonneg ..))
  rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, tail_sum, Row.dim_sum, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tail₂_nonneg ..) (le_max_left ..) _)
      A.dim_pos.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tail₂_nonneg ..) (le_max_right ..) _)
      B.dim_pos.le)

theorem strong_sum (g : ∀ i, (a i).Same (b i)) (h : A.Same B)
    {M : BT.Limit u (fun i => S i (g i).sum) (T h.sum)}
    (hx : L.Strong x p) (hy : K.Strong y q)
    (hz : M.Rep (fun i => (S i).sum (g i) (x i) (y i)) (T.sum h p q)) :
    M.Strong (fun i => (S i).sum (g i) (x i) (y i)) (T.sum h p q) := by
  refine ⟨hz, hz.bounded, fun ε hε => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hx.tame.tails ε hε
  obtain ⟨t, _, ht'⟩ := hy.tame.tails ε hε
  refine ⟨max s t, le_max_of_le_left hs, ?_⟩
  filter_upwards [hs', ht'] with i h₁ h₂
  exact (tail_sum_le ..).trans_lt (max_lt
    ((tail₂_antitone _ _ (le_max_left ..)).trans_lt h₁)
    ((tail₂_antitone _ _ (le_max_right ..)).trans_lt h₂))

theorem strong_mul
    {M : BT.Limit u (fun i => S i (a i * b i)) (T (A * B))}
    (hm : ∀ {x y p q}, L.Rep x p → K.Rep y q →
      M.Rep (fun i => (S i).mul (x i) (y i)) (T.mul p q))
    (hx : L.Strong x p) (hy : K.Strong y q) :
    M.Strong (fun i => (S i).mul (x i) (y i)) (T.mul p q) := by
  have h₀ : M.Strong (fun i => (S i).mul (0 : S i (a i)) 0) (T.mul (0 : T A) 0) := by
    simpa using BT.Limit.Strong.zero M
  have h₁ := (h₀.iff_tendsto_dist (hm L.rep_zero hy.rep)).mpr (by
    simpa only [dist_mul_right] using (BT.Limit.Strong.zero K).tendsto_dist hy)
  exact (h₁.iff_tendsto_dist (hm hx.rep hy.rep)).mpr (by
    simpa only [dist_mul_left] using (BT.Limit.Strong.zero L).tendsto_dist hx)

end

variable {S : ∀ i, LMS (C i)}
    {x : ∀ i, S i (a i)} {y : ∀ i, S i (b i)} {p : T A} {q : T B}
    {L : BT.Limit u (fun i => S i (a i)) (T A)}
    {K : BT.Limit u (fun i => S i (b i)) (T B)}

private theorem cross_eq (x : T A) (y : T B) :
    T.cross x y =
      (dist 0 y ^ 2 - (dist (T.mul x 0) (T.mul 0 y) ^ 2 -
        dist (T.mul x (0 : T B)) (T.mul 0 0) ^ 2)) / 2 := by
  simp only [T.dist_mul_sq, T.cross_zero_left, T.cross_zero_right, dist_self]
  ring

theorem tendsto_cross
    {M : BT.Limit u (fun i => S i (a i * b i)) (T (A * B))}
    (hm : ∀ {x y p q}, L.Rep x p → K.Rep y q →
      M.Rep (fun i => (S i).mul (x i) (y i)) (T.mul p q))
    (hx : L.Rep x p) (hy : K.Strong y q) :
    Tendsto (fun i => (S i).cross (x i) (y i)) u (𝓝 (T.cross p q)) := by
  have h := (hm hx K.rep_zero).anchored
    (strong_mul hm (.zero _) hy) (strong_mul hm (.zero _) (.zero _))
  simp only [cross_eq]
  exact ((((BT.Limit.Strong.zero _).tendsto_dist hy).pow 2).sub h).div_const 2

theorem centered
    {M : BT.Limit u (fun i => S i (a i * a i)) (T (A * A))}
    (hm : ∀ {x y p q}, L.Rep x p → L.Rep y q →
      M.Rep (fun i => (S i).mul (x i) (y i)) (T.mul p q))
    (hx : L.Rep x p) (hc : ∀ᶠ i in u, (S i).Centered (x i)) : T.Centered p := by
  obtain ⟨y, hy⟩ := L.strong_surj p
  rw [T.centered_iff]
  exact tendsto_nhds_unique ((tendsto_cross hm hx hy).congr'
    (hc.mono fun i hi => hi.cross_left (y i))) tendsto_const_nhds

end OAI.NumberTheory.Langlands.LMS.LimitLift
