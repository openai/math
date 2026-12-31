module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.Window

/-!
# Running a store in a pressure trial
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store

open LExt Transport

variable {p : ℕ} [Fact p.Prime]

variable {X : Type} [Dist X] [Zero X] {s : Shelf} {H : ℕ} {I : Type}

/-- Store plus window data at one cluster. -/
structure Run (p : ℕ) [Fact p.Prime] (X : Type) [Dist X] [Zero X]
    (I : Type) where
  K : LExt p
  π : K
  hπ : IsUnif π
  s : Shelf
  H : ℕ
  q : Slice s H
  c : ℕ
  g : I → Gp p
  z : I → F p
  cluster : K.Cluster c g
  roots : ∀ i, K.Root π (g i) (z i)
  low : Gauge p
  high : Gauge p
  c₀ : ℝ
  D : ℝ
  ch : Chart p
  w : Window ch c₀ c H π low high D
  σ : ℝ
  hσ : 0 < σ
  raw : Gp p → ℝ → X
  S : Finset (QpBar p)
  C : ℝ
  η : ℝ
  cost : ℝ
  booth : Booth p X
  v : booth.Valid ch c₀ low high D s σ raw S C η cost
  cutoff : c ≤ H
  defect : D ≤ H
  top : K.tail H = ⊥
  tiny : K.ht H < 1
  tax : K.tax c ≤ q.gap

namespace Run

open ArithmeticGeometry.Langlands

variable (r : Run p X I)

def passive (j : ℕ) := r.booth.passive (r.q.idx j)
def sep (i j) := r.K.touch (r.K.proj (r.g i)) (r.K.proj (r.g j))

open Sweep

def cash (j : ℕ) := r.booth.wallet (r.q.idx j)

def plan : Plan p (F p) I where
  dom := r.ch.dom
  top := r.q.n
  price := r.q.price
  normSq j x := dist (r.passive j x) 0 ^ 2 / r.σ ^ 2
  step j x := dist (r.passive j x) (r.passive (j + 1) x) ^ 2 / r.σ ^ 2
  same j x y := r.passive j x = r.passive j y
  z := r.z
  pair := r.sep
  V := r.booth.gram.yy
  stage j := r.K.ht (r.q.level r.c j)
  rebate j := r.cash j - r.cash (j + 1)

def ticket : Ticket (F p) I X where
  market := r.plan.toMarket
  passive := r.passive
  gram := r.booth.gram
  plate i := r.booth.plate (r.g i)

lemma delta (j) : r.plan.delta j = r.s.delta (r.q.idx j) := by
  change r.s.price (r.q.idx (j + 1)) - _ = _
  rw [r.q.idx_succ]
  rfl

lemma start : r.plan.start = r.K.ht r.H :=
  congrArg r.K.ht (r.q.level_top r.cutoff)

lemma beginning : r.plan.stage 0 = r.K.ht r.c :=
  congrArg r.K.ht (r.q.level_zero _)

lemma rebates : r.plan.rebates ≤ r.cost := by
  have e : r.plan.rebates = r.cash 0 - r.cash r.q.n :=
    Finset.sum_range_sub' _ _
  exact e.le.trans ((sub_le_self _ (r.v.budget _).1).trans (r.v.budget _).2)

lemma nnH : 0 ≤ (r.H : ℝ) := Nat.cast_nonneg _
lemma nnc : 0 ≤ (r.c : ℝ) := Nat.cast_nonneg _

lemma in_disc (i) (x : BLine (F p)) (h : x (r.z i) ≤ pRad p (r.K.ht r.c)) :
    x ∈ r.ch.dom :=
  r.w.tube _ (r.cluster.cut i) _ (r.roots i) _ h

lemma rebate (j i x) (h : Deep p (x - r.z i) (r.plan.stage j)) :
    r.plan.step j x / (2 * r.plan.delta j) ≤
      r.plan.delta j * r.plan.V / 2 + r.plan.rebate j := by
  have hc := r.q.level_ge r.c j
  have inx : r.ch.In x :=
    r.in_disc i _ (by
      rw [BLine.pt_apply, dist_eq_norm]
      exact (h.mono (r.K.ht_strict.monotone hc)).norm_le)
  have d := r.w.pay _ (r.cluster.cut i) _ (r.roots i)
    _ hc (r.q.level_le r.cutoff j) _ inx h
  have w : min r.D (r.q.price j - 1) ≤ min r.D (r.q.level r.c j) :=
    le_min (min_le_left ..)
      ((min_le_min r.defect (le_refl _)).trans (le_max_right ..))
  have v := r.v.discount (r.q.idx j) x inx (d.mono w)
  rw [← r.q.idx_succ] at v
  rw [r.delta]
  exact v

variable [Fintype I]

lemma off : r.plan.off = fun _ ↦ r.K.row r.c :=
  funext (r.cluster.sum_touch)

def diff (i j) := (r.K.proj (r.g i))⁻¹ * r.K.proj (r.g j)

lemma load (i) {b} (hb : 0 ≤ b) :
    r.plan.load i (r.K.ht b) = ∑ j, r.K.cap b (r.diff i j) := by
  classical
  have e (j) : r.K.cap b (r.diff i j) =
      (if i = j then r.K.ht b else 0) + min (r.sep i j) (r.K.ht b) := by
    split
    · subst j
      rw [sep, diff, r.K.touch_self, inv_mul_cancel, r.K.cap_one,
        min_eq_left (r.K.ht_nonneg hb), add_zero]
    · rename_i h
      rw [diff, r.K.cap_of_ne b (r.cluster.mul_ne h), min_comm, zero_add]
      rfl
  simp_rw [e, Finset.sum_add_distrib]
  simp
  rfl

lemma load_cut (i) : r.plan.load i (r.K.ht r.c) ≤ r.q.price 0 / 2 := by
  refine le_trans (le_trans ?_ r.tax) r.q.gap_half
  rw [r.load i r.nnc]
  have e (j) : r.K.cap r.c (r.diff i j) = r.K.ht r.c :=
    r.K.cap_of_tail r.nnc (r.cluster.mul_mem i j)
  simp [e, LExt.tax, ← r.cluster.card, Nat.card_eq_fintype_card]

variable [Theory p]

lemma load_stage (j i) :
    r.plan.load i (r.K.ht (r.q.level r.c j)) + r.q.gap ≤ r.q.price j := by
  by_cases h : r.q.price j - 1 ≤ r.c
  · rw [Slice.level, max_eq_left ((min_le_right ..).trans h)]
    exact (add_le_add (r.load_cut i) r.q.gap_half).trans
      ((add_halves _).le.trans (r.q.price_mono (Nat.zero_le _)))
  · have b := r.q.level_nn r.c j
    rw [r.load i b]
    exact (add_le_add (r.cluster.sum_cap_le i b) r.q.gap_le_one).trans
      (le_sub_iff_add_le.mp (max_le (not_le.mp h).le (min_le_right ..)))

lemma sound {C} (hc : r.C ≤ C) (ha : r.q.price r.q.n ≤ C) :
    r.plan.Sound C r.q.gap where
  open_dom := r.w.isOpen
  in_dom i x hx := r.in_disc i x (r.beginning ▸ hx)
  pair_depth i j :=
    r.cluster.depth r.nnc r.hπ r.roots
      (fun k ↦ (r.K.contact_le r.nnH r.top k).trans_lt r.tiny)
  pair_self i := r.K.touch_self _
  pair_nonneg _ _ := r.K.touch_nonneg _ _
  pair_le _ _ := (r.K.contact_le r.nnH r.top _).trans r.start.ge
  stage_nonneg := r.K.ht_nonneg (r.q.level_nn ..)
  stage_mono _ _ h _ := r.K.ht_strict.monotone (r.q.level_mono _ h)
  stage_rat j _ := r.K.ht_rat (r.q.level_nn ..) (r.q.level_rat ..)
  load_le j _ := r.load_stage j
  terminal i := by rw [r.beginning]; exact r.load_cut i
  price_rat _ _ := r.s.rational _
  price_le _ hj := (r.q.price_mono hj).trans ha
  delta_ge j hj := by rw [r.delta]; exact r.q.step j hj
  V_nonneg := by
    change 0 ≤ r.booth.gram.yy
    have t := r.v.metric 1 0 0 1 0 0 0 zero_le_one le_rfl
    simpa [Gram.eval] using (sq_nonneg _).trans t.le
  capped j _ x hx := (r.v.capped _ x hx).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rebate_ok j _ := r.rebate j
  agree j _ x y hx hy e :=
    r.v.agreement _ x y hx hy (r.w.close x y hx hy (r.start ▸ e))

omit [Theory p]

lemma valid {h T cost C : ℝ}
    (m : r.plan.Quote p h T r.plan.z r.plan.off r.plan.V cost)
    (hc : r.C ≤ C) (ha : r.q.price r.q.n ≤ C) :
    r.ticket.Valid p h T r.z (fun _ ↦ r.K.row r.c) r.σ (r.raw ∘ r.g) C r.η cost where
  toQuote := by rw [r.off] at m; exact m
  norm _ _ _ _ := (mul_div_cancel₀ _ (pow_ne_zero _ r.hσ.ne')).symm
  step _ _ _ _ := (mul_div_cancel₀ _ (pow_ne_zero _ r.hσ.ne')).symm
  same _ _ _ _ _ _ := id
  origin _ := r.v.origin _
  common _ _ := r.v.common _ _
  metric _ := r.v.metric _
  raw_eq _ := r.v.raw_eq _
  rr := r.v.rr
  close := r.v.close
  pp_le := r.v.pp_le.trans hc
  yy_le := r.v.yy_le.trans hc
  price_le := ha
  grading :=
    r.v.grading (r.q.idx r.q.n) r.g r.z
      (fun i ↦ r.w.root _ (r.cluster.cut i) _ (r.roots i))

end Run

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store
