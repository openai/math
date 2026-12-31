module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh.CellLower

/-!
Cell smoothing argument. The tensor estimate used in the upper bound
is factored out as `Control`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh

open ArithmeticIntersections Arith
open scoped Ac NNReal

variable {R : Arith} [Compatible R]

/-- The tensor estimates needed for cell price smoothing. -/
structure Control (R : Arith) [Compatible R] : Prop where
  rect : Rectangle R
  cylinder {B E : R.Bundle} (he : E.Neutral) (X : B.Cut) (L : CutTilt B.Cut) (u : ℝ) :
    pot (B.tensor E) ((tRight _).sub X) (liftL B E L) u ≤ E.rank * pot B X L u
  sharp {B E : R.Bundle} {J : E.Cut} {l : ℝ} (hj : Cheap E J l) (X C : B.Cut)
      (u r : ℝ) (hr : r = 0 ∨ (r = l ∧ C = ⊥)) :
    (B.tensor E).degree.capacity (impose B E X C J) u ≤ B.degree.capacity X (u-r)
  inside {B E : R.Bundle} (hB : B.Neutral)
    {J : E.Cut} {l : ℝ} (hj : Cheap E J l)
    {V C : B.Cut} {T : (B.tensor E).Cut} (ht : T ≤ impose B E V C J)
    (L : CutTilt B.Cut) {u : ℝ} (hu : 0 ≤ u) :
    pay (B.tensor E) (liftL B E L) u T ≤
      ↑(rk J * pot B V L (u - l) + rk (V ⊓ C) * (rk J * l + (1 - rk J) * u))

variable {B E : R.Bundle} {J : E.Cut} {l : ℝ≥0} {u : ℝ}

lemma pot_mono (B : R.Bundle) {X Y : B.Cut} (h : X ≤ Y) (L : CutTilt B.Cut) (u : ℝ) :
    pot B X L u ≤ pot B Y L u :=
  Degree.capacity_mono _ h u

lemma pot_nonneg (B : R.Bundle) (X : B.Cut) (L : CutTilt B.Cut) (u : ℝ) :
    0 ≤ pot B X L u := Degree.capacity_nonneg _ _ _

lemma pot_inf (B : R.Bundle) {Y W M Z : B.Cut} (L : CutTilt B.Cut) (u : ℝ)
    (hy : Y ≤ M) (hw : W ≤ M) (hz : Y ⊓ W ≤ Z) (hmax : pot B M L u ≤ pot B W L u) :
    pot B Y L u ≤ pot B Z L u := by
  have sup := (pot_mono B (sup_le hy hw) L u).trans hmax
  have both : pot B Y L u + pot B W L u ≤ pot B (Y ⊔ W) L u + pot B (Y ⊓ W) L u :=
    Degree.capacity_supermod _ u Y W
  linarith [pot_mono B hz L u]

lemma pot_intersect (ctrl : Control R) (hj : Cheap E J (l : ℝ))
    {X V : B.Cut} (hx : V ≤ X) (C : B.Cut) (L : CutTilt B.Cut)
    (hv : pay B L u V = pot B X L u) :
    pot (B.tensor E) (impose B E X C J) (liftL B E L) u ≤
      pot (B.tensor E) (impose B E V C J) (liftL B E L) u := by
  refine pot_inf _ _ _ inf_le_left ((tRight _).sub_mono hx) ?_ ?_
  · exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  · refine (ctrl.cylinder hj.neutral X L u).trans ?_
    obtain ⟨d,hd⟩ := has_d B hv
    rw [hj.rank, one_mul, ← EReal.coe_le_coe_iff, ← hv,
      ← pay_right B E ctrl.rect hj.neutral hj.rank L u hd]
    exact pay_le _ le_rfl

def second (l : ℝ) (f : ℝ → ℝ) (u : ℝ) := f (u + l) - 2 * f u + f (u - l)

lemma upper (ctrl : Control R) (hj : Cheap E J (l : ℝ)) (hu : 0 ≤ u)
    (hB : B.Neutral) (X C : B.Cut) (L : CutTilt B.Cut) :
    pot (B.tensor E) (impose B E X C J) (liftL B E L) u -
      pot B X ((l,C)::L) u ≤
      (1 - rk J) * u * B.rank + second l (pot B X L) u := by
  obtain ⟨V, hx, hv⟩ := opt B X L u
  have a : pot (B.tensor E) (impose B E X C J) (liftL B E L) u ≤
      rk J * pot B V L (u - l) + rk (V ⊓ C) * (rk J * l + (1 - rk J) * u) := by
    refine (pot_intersect ctrl hj hx C L hv).trans ?_
    apply Degree.capacity_le
    exact fun _ ht => ctrl.inside hB hj ht L hu
  have m := pot_mono B hx L (u - l)
  obtain ⟨d,hd⟩ := has_d B hv
  have b := pay_le B (u := u) (L := (l,C)::L) hx
  have c := pay_le B (u := u+l) (L := L) hx
  rw [pay_of _ _ _ hd, EReal.coe_eq_coe_iff] at hv
  rw [pay_of _ _ _ hd, EReal.coe_le_coe_iff] at b c
  rw [CutTilt.charge_cons, gap] at b
  have z := sub_nonneg.mpr (rk_le B (V ⊓ C))
  have slack := mul_nonneg hj.deficit_nonneg
    (add_nonneg (add_nonneg (pot_nonneg B V L (u - l))
      (mul_nonneg l.2 (rk_nonneg (V ⊓ C)))) (mul_nonneg hu z))
  unfold second
  linear_combination (norm := (ring_nf!; exact le_rfl)) a + m + b + c - 2 * hv + slack

lemma telescope (l : ℝ≥0) (w : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    sweep l w m (second l f) =
      (f (w + m * l) - f (w + m * l - l)) - (f w - f (w - l)) := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    unfold sweep at ih ⊢
    rw [Finset.sum_range_succ, ih, second, Nat.cast_succ]
    ring_nf

lemma second_bound (B : R.Bundle) (X : B.Cut) (L : CutTilt B.Cut)
    (l : ℝ≥0) (w : ℝ) (m : ℕ) :
    sweep l w m (second l (pot B X L)) ≤ (l : ℝ) * B.rank := by
  rw [telescope]
  have z : pot B X L (w - l) ≤ pot B X L w :=
    Degree.capacity_monotone _ _ (sub_le_self _ l.2)
  refine (sub_le_self _ (sub_nonneg.mpr z)).trans ?_
  refine (Degree.capacity_sub_le _ _ (sub_le_self _ l.2)).trans ?_
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left (rk_le B X) l.2

lemma sweep_cmp {l : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) (m : ℕ) {d r : ℝ} (hr : 0 ≤ r)
    (hd : d * sweep l w m (fun u => u) ≤ (l : ℝ))
    {f g q : ℝ → ℝ} (hq : sweep l w m q ≤ (l : ℝ) * r)
    (hl : ∀ {u}, 0 ≤ u → g u - d * u * r ≤ f u)
    (hu : ∀ {u}, 0 ≤ u → f u - g u ≤ d * u * r + q u) :
    |sweep l w m f - sweep l w m g| ≤ (2 * (l : ℝ)) * r := by
  rw [show 2 * (l : ℝ) * r = l * r + l * r by ring]
  have h := mul_le_mul_of_nonneg_right hd hr
  rw [abs_sub_le_iff]
  constructor
  · refine le_trans ?_ (add_le_add h hq)
    unfold sweep
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => hu (by positivity)
  · refine le_trans ?_ (h.trans (le_add_of_nonneg_right (by positivity)))
    unfold sweep
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => sub_le_comm.mp (hl (by positivity))

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

def Supply (t : VTape R G) : Prop :=
  ∀ {l ε : ℝ}, 0 < l → 0 < ε → ∃ E J, Cheap E J l ∧ 1 - rk J ≤ ε ∧ t.s.Core E J

lemma Supply.hasSteps (ctrl : Control R) {t : VTape R G} (hs : Supply t) :
    HasSteps t := by
  intro l hl w hw m
  let A := sweep l w m (fun u => u)
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨E,J,hj,hd,hc⟩ := hs hl (div_pos hl (show 0 < A + 1 by positivity))
  have bound : (1 - rk J) * A ≤ (l : ℝ) := by
    have := (le_div_iff₀ (by positivity)).mp hd
    linarith [hj.deficit_nonneg]
  refine ⟨E,J,hj.neutral,hj.rank,hc,ctrl.sharp hj,?_⟩
  intro B hB X C hC L
  have hr := (rk_nonneg X).trans (rk_le B X)
  exact sweep_cmp hw m hr bound (second_bound B X L l w m)
    (fun hu => lower ctrl.rect hj hu hB X hC L) (fun hu => upper ctrl hj hu hB X C L)

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
