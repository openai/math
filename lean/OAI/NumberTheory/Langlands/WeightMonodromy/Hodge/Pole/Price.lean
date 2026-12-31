module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Volley

/-!
# Fee calculation

Before pads, the defect pays:

* y fee u
* widget fee (r+v)m
* cyclotomic depth n(J−1)m at center or nJm at terminals.

At center this totals u + (price J)m; at terminals it is higher by nm,
but there is also an extra weight charge (r+w)m at terminals. Thus
n-r-w is our saving margin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]
variable {s : Stage} {J u d N : ℕ} {w : Grade} {c : Column}

structure FitsY (s : Stage) (w : Grade) (u : ℕ) : Prop where
  cost : w.slope * s.m ≤ u
  center : feeY s ≤ u

lemma FitsY.costX (h : FitsY s w u) (c : Column) :
    (w.up c.r).slope * s.m ≤ (u + c.fee s : ℕ) := by
  rw [Grade.slope_up, add_mul, Nat.cast_add]
  refine add_le_add h.cost ?_
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_right ..)

lemma FitsY.enough (h : FitsY s w u) {K J N : ℕ}
    (hb : s.b = K*s.m) (hJ : 2 ≤ J) (hN : K ≤ N) :
    Enough s J N w u := by
  refine ⟨h.cost, le_add_of_nonneg_of_le (sub_nonneg.mpr h.cost) ?_⟩
  rw [hb, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_trans (by exact_mod_cast Nat.le_succ_of_le hN : (K : ℝ) ≤ N+1)
    (le_mul_of_one_le_right (by positivity) (by
      have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      linarith))

lemma Enough.extra (h : Enough s J N w u) (k : ℕ) : Enough s J N w (u+k) :=
  ⟨h.cost.trans (by exact_mod_cast Nat.le_add_right ..),
    h.order.trans (by push_cast; gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))⟩

def Column.depth (c : Column) (s : Stage) (J : ℕ) : ℕ :=
  c.n*(J-1)*s.m

lemma Column.price_mul (c : Column) (s : Stage) (J : ℕ) :
    c.price J * s.m = c.fee s + c.depth s J :=
  add_mul ..

variable [Theory] {X : Type}

structure FitsX (s : Stage) (P : Template p X) (J d u : ℕ) (c : Column)
    (win : Prop) (N : ℕ) : Prop where
  enough : Enough s J N (P.w.up c.r) (u+c.fee s)
  terminal : P.Ω ≠ 0 →
    s.b ≤ (u : ℝ) + c.fee s - (P.w.up c.r).slope*s.m + c.n*J*s.m
  center : P.Ω ≠ 0 → ¬win → s.b ≤ u + c.fee s + c.depth s J
  hit : win → s.b - d = u + c.fee s + c.depth s J

lemma fits_clean {K : ℕ} {P : Template p X} (hp : P.Ω = 0)
    (h : FitsY s P.w u) (hb : s.b = K*s.m) (hJ : 2 ≤ J)
    (hN : K ≤ (N+1)*(J-1)) :
    FitsX s P J d u c False N := by
  refine ⟨⟨h.costX _, le_add_of_nonneg_of_le (sub_nonneg.mpr (h.costX _)) ?_⟩,
    fun hn => (hn hp).elim, fun hn => (hn hp).elim, False.elim⟩
  rw [hb, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hn := (Nat.cast_le (α := ℝ)).mpr hN
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show 1 ≤ J by omega),
    Nat.cast_one] using hn

namespace Plan

variable {B : Blocks p} {b : Band p} {F : Frame b B.X}
  {I : Type} {K l : ℕ} {g : ℝ} {C : I → Column} {P R : Template p B.X} {a : I}

lemma fits_first (h : Plan F K l J g C P R a) (hy : feeY s = l*s.m) :
    FitsY s P.w (feeY s) := by
  refine ⟨?_, le_rfl⟩
  rw [hy, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h.first_weight (Nat.cast_nonneg _)

lemma fits_second (h : Plan F K l J g C P R a) (hy : feeY s = l*s.m)
    (hb : s.b = K*s.m) (hd : d ≤ g*s.m) :
    ∃ u, FitsY s R.w u ∧
      ∀ i (N : ℕ), (C i).n*J ≤ (N+1)*(J-1) → FitsX s R J d u (C i) (i = a) N := by
  have budget : (C a).price J * s.m + l*s.m + d ≤ s.b := by
    rw [hb, ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [←add_mul]
    refine (add_le_add le_rfl hd).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right h.budget (Nat.cast_nonneg _)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show d + (C a).price J * s.m ≤ s.b by omega)
  have hl : l*s.m ≤ u := by omega
  have fy : FitsY s R.w u :=
    ⟨(mul_le_mul_of_nonneg_right h.second_weight (Nat.cast_nonneg s.m)).trans
      (by exact_mod_cast hl), hy.trans_le hl⟩
  refine ⟨u, fy, fun i N hN => ?_⟩
  have hit : i = a → s.b = d + (u + (C i).fee s + (C i).depth s J) := by
    intro he
    rw [he, hu, Column.price_mul]
    ac_rfl
  have lose (hne : i ≠ a) : s.b ≤ u + (C i).fee s + (C i).depth s J := by
    rw [hu, add_assoc u, ← Column.price_mul, add_comm _ u]
    apply Nat.add_le_add_left
    rw [add_comm, ←Nat.cast_le (α := ℝ)]
    push_cast
    refine (add_le_add le_rfl hd).trans ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (h.cheapest i hne) (Nat.cast_nonneg _)
  have hJ : 1 ≤ J := le_trans (by decide) h.speed
  have term :
      s.b ≤ (u : ℝ) + (C i).fee s - (R.w.up (C i).r).slope*s.m + (C i).n*J*s.m := by
    have hx := (Nat.cast_le (α := ℝ)).mpr
      (show s.b ≤ d + (u + (C i).fee s + (C i).depth s J) by
        by_cases he : i = a
        · exact (hit he).le
        · exact (lose he).trans (Nat.le_add_left ..))
    rw [Grade.slope_up]
    unfold Column.depth at hx
    push_cast [hJ] at hx
    linarith only [hd, hx, mul_le_mul_of_nonneg_right (h.gain i) (Nat.cast_nonneg s.m)]
  refine ⟨⟨fy.costX _, ?_⟩, fun _ => term, fun _ => lose, fun he => by rw [hit he]; omega⟩
  rw [Nat.cast_add]
  refine term.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  have hn := (Nat.cast_le (α := ℝ)).mpr hN
  push_cast [hJ] at hn
  exact hn

end Plan

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
