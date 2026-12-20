module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Basic

/-!
## Localization and test estimates

Bands for the likelihood score. Includes an estimate that will let us
use guessing success in place of entropy bookkeeping: test against
a dominating outgoing mass and divide the resulting value by `N ^ θ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Game
open Real MeasureTheory

variable {p : Param} {L : Type*} [Lattice L]
variable {g g' : Game p L} {I : Seg L} {s t z : ℝ}

/-- A band containing all threshold changes. -/
structure Band (g : Game p L) (I : Seg L) (s t : ℝ) : Prop where
  low : g.Opt I s I.snd
  high : g.Opt I t I.fst

lemma Band.widen (b : g.Band I s t) {s' t' : ℝ} (hs : s' ≤ s) (ht : t ≤ t') :
    g.Band I s' t' := ⟨b.low.lower hs, b.high.higher ht⟩

lemma Band.left (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.left h.mem) z t :=
  ⟨h.left, b.high.restrict (I.left_le h.mem) (I.left h.mem).fst_mem⟩

lemma Band.right (b : g.Band I s t) {x} (h : g.Opt I z x) :
    g.Band (I.right h.mem) s z :=
  ⟨b.low.restrict (I.right_le h.mem) (I.right h.mem).snd_mem, h.right⟩

lemma Band.lower (b : g.Band I s t) : exp (K p * s) * I.d g.a ≤ I.d g.b := by
  rw [← sub_nonpos, ← d_obj]
  exact sub_nonpos.mpr (b.low.le I.fst_mem)

lemma Band.upper (b : g.Band I s t) : I.d g.b ≤ exp (K p * t) * I.d g.a := by
  rw [← sub_nonneg, ← d_obj]
  exact sub_nonneg.mpr (b.high.le I.snd_mem)

lemma Band.upper_zero (b : g.Band I s 0) : I.d g.b ≤ I.d g.a := by simpa using b.upper

/-- A perturbation bounded by `e` in score. -/
structure Near (g g' : Game p L) (e : ℝ) : Prop where
  a_lo (J : Seg L) : exp (-e / ρ p) * J.d g.a ≤ J.d g'.a
  a_hi (J : Seg L) : J.d g'.a ≤ exp (e / ρ p) * J.d g.a
  b_lo (J : Seg L) : exp (-e / θ p) * J.d g.b ≤ J.d g'.b
  b_hi (J : Seg L) : J.d g'.b ≤ exp (e / θ p) * J.d g.b

lemma Band.perturb (b : g.Band I s t) {e} (h : Near g g' e) :
    g'.Band I (s-e) (t+e) := by
  constructor
  · refine (opt_snd _ _).mpr fun x hx => ?_
    have hn := (opt_snd _ _).mp b.low x hx
    rw [d_obj, sub_nonpos] at hn ⊢
    refine (mul_le_mul_of_nonneg_left (h.a_hi _) (exp_pos _).le).trans (le_trans ?_ (h.b_lo _))
    rw [← mul_assoc, ← exp_add, show K p * (s-e) + e / ρ p = -e / θ p + K p * s by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le
  · refine (opt_fst _ _).mpr fun x hx => ?_
    have hn := (opt_fst _ _).mp b.high x hx
    rw [d_obj, sub_nonneg] at hn ⊢
    refine (h.b_hi _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.a_lo _) (exp_pos _).le))
    rw [← mul_assoc, ← exp_add, show K p * (t+e) + -e / ρ p = e / θ p + K p * t by
        unfold K; ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (exp_pos _).le

lemma band_zero (h : g.a = g.b) : g.Band I 0 0 := by
  constructor <;> [rw [opt_snd]; rw [opt_fst]] <;> simp [d_obj, h]

/-- Change of normalization: moving the score origin to r
and scaling both masses by c. -/
structure Rebase (g g' : Game p L) (r c : ℝ) : Prop where
  pos : 0 < c
  a (J : Seg L) : J.d g'.a = c * exp (r / ρ p) * J.d g.a
  b (J : Seg L) : J.d g'.b = c * exp (-r / θ p) * J.d g.b

variable {r c : ℝ}

lemma Rebase.cost (h : Rebase g g' r c) {x} (hx : x ∈ I) (z : ℝ) :
    g'.cost I z x = c * g.cost I (z+r) x := by
  rw [g'.cost_eq _ _ hx, g.cost_eq _ _ hx, h.a, h.b]
  rw [add_div, exp_add, neg_add, add_div, exp_add]
  ring

lemma Rebase.risk (h : Rebase g g' r c) (I) (z : ℝ) :
    g'.risk I z = c * g.risk I (z+r) := by
  apply le_antisymm
  · refine (div_le_iff₀' h.pos).mp (g.le_risk _ fun x hx => (div_le_iff₀' h.pos).mpr ?_)
    rw [← h.cost hx]
    exact g'.risk_le_cost _ _ hx
  · refine g'.le_risk _ fun x hx => ?_
    rw [h.cost hx]
    exact mul_le_mul_of_nonneg_left (g.risk_le_cost _ _ hx) h.pos.le

lemma Rebase.value (h : Rebase g g' r c) (I) : g'.value I = c * g.value I := by
  unfold Game.value
  simp_rw [h.risk, integral_const_mul, integral_add_right_eq_self]

lemma Rebase.opt (h : Rebase g g' r c) {x} (ho : g.Opt I z x) :
    g'.Opt I (z-r) x := by
  refine ⟨ho.mem, fun hy => (g'.cost_cmp I).mp ?_⟩
  rw [h.cost ho.mem, h.cost hy, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ((g.cost_cmp I).mpr (ho.le hy)) h.pos.le

lemma Band.rebase (b : g.Band I s t) (h : Rebase g g' r c) :
    g'.Band I (s-r) (t-r) := ⟨h.opt b.low, h.opt b.high⟩

lemma lower_test {n v : ℝ} (hn : 0 < n)
    (h : ∀ x (hx : x ∈ I), v ≤ (I.left hx).d g.a + (I.right hx).d g.b / n) :
    v ≤ g.value I / n ^ (θ p) := by
  rw [rpow_def_of_pos hn, le_div_iff₀ (exp_pos _), mul_comm v]
  have htent := integrable_tent p 0 (log n * θ p)
  rw [show exp (log n * θ p) = _ from
      (by simpa using (integral_tent p 0 (log n * θ p)).symm :
        _ = ∫ z, tent p 0 (log n * θ p) z), ← integral_mul_const]
  refine integral_mono (htent.mul_const v) (g.risk_int I) fun z =>
    g.le_risk _ fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (h x hx) (tent_nn ..)).trans ?_
  rw [g.cost_eq _ _ hx, mul_add, tent, sub_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..)
    ((I.left hx).d_nonneg g.mono_a)) ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (div_nonneg
    ((I.right hx).d_nonneg g.mono_b) hn.le)).trans ?_
  rw [show (log n * θ p - z) / θ p = log n + -z / θ p by
        have := θ_pos p; field_simp; ring,
    exp_add, exp_log hn]
  exact le_of_eq (by field_simp)

lemma value_diag (h : g.a = g.b) : g.value I = I.d g.a := by
  refine le_antisymm (g.value_le I le_rfl (by rw [h])) ?_
  have hi : I.d g.a ≤ g.value I / (1 : ℝ) ^ θ p := by
    apply lower_test one_pos
    simp [h, Seg.d_split]
  simpa using hi

/-- Guessing budget on a subinterval of a bin with upper threshold zero.

Here g' is the auxiliary game against an upper bound. A mass `f` corresponding
to any one hypothesis contributes `Δf / n` to the outgoing increments of g. -/
lemma Band.guess (b : g.Band I s 0) {n : ℝ} (hn : 0 < n) (f : L → ℝ)
    (hf : ∀ U : Seg L, U.d f / n ≤ U.d g.b) (ha : g'.a = g.a)
    (hb : ∀ U : Seg L, U.d f ≤ U.d g'.b)
    {J : Seg L} (hJ : J ≤ I) :
    J.d f / n ≤ g'.value J / n ^ (θ p) + (g.obj 0 J.fst - g.obj 0 I.fst) := by
  rw [← sub_le_iff_le_add]
  refine lower_test hn fun x hx => ?_
  rw [← J.d_split hx f, add_div, add_sub_right_comm, ha]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (hb _) hn.le)
  rw [sub_le_iff_le_add]
  refine (hf _).trans ?_
  have hs := b.high.le (I.mem_mono hJ hx)
  simp only [Seg.d, Seg.left_fst, Seg.left_snd, obj, mul_zero, exp_zero, one_mul] at hs ⊢
  linarith

end OAI.NumberTheory.ShaFiniteness.Thermal.Game
