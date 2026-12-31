module

public import OAI.Optimization.Langlands.Fee
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimization with fees

For strike `r` between zero and one, approximate a target cut `x` by
`u`, paying the fee plus a linear combination of the two directed gaps.
We prove two stability lemmas:

1. With a left-continuous choice of optimizers as the strike varies,
   a near-optimizer just **below** a positive strike is close to the
   chosen optimizer at that strike.
2. Given a complementary pair of low-fee cuts and two targets splitting
   along that pair, near-optimizers glue to give a near-optimizer for the
   glued target.

Used to lift optimizers in P2 (`fc:C:optimize` and `cover`).
-/

@[expose] public section
noncomputable section
namespace OAI.Optimization.Langlands.Fee

open NumberTheory.Langlands

open Filter Topology

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (f : Fee L)

/-- Payoff (lower is better). -/
def pay (r : ℝ) (x u : L) : ℝ :=
  f u + r * gap u x + (1-r) * gap x u

/-- Within ε of optimal. -/
def Near (r : ℝ) (x u : L) (ε : ℝ) : Prop :=
  ∀ w, f.pay r x u ≤ f.pay r x w + ε

lemma pay_self (r x) : f.pay r x x = f x := by simp [pay]

lemma pay_eq (r x u) :
    f.pay r x u = f u + r * rk u + (1-r) * rk x - rk (u ⊓ x) := by
  unfold pay gap; rw [inf_comm x u]; ring

lemma pay_half (x u) : 2 * f.pay (1/2) x u = 2 * f u + rdist x u := by
  unfold pay rdist; ring

lemma pay_change (r r' x u) :
    f.pay r' x u = f.pay r x u + (r'-r) * (rk u - rk x) := by
  rw [pay_eq, pay_eq]; ring

section

variable {r : ℝ}

lemma pay_nonneg (hr : r ∈ Set.Ioc 0 1) (x u) : 0 ≤ f.pay r x u :=
  add_nonneg (add_nonneg (f.nonneg _) (mul_nonneg hr.1.le (gap_nonneg ..)))
    (mul_nonneg (sub_nonneg.mpr hr.2) (gap_nonneg ..))

lemma pay_one_bot (x) : f.pay 1 x ⊥ = 0 := by simp [pay, gap]

lemma pay_submod (hr : r ∈ Set.Ioc 0 1) (x y u v) :
    f.pay r (x ⊔ y) (u ⊔ v) + f.pay r (x ⊓ y) (u ⊓ v) ≤
      f.pay r x u + f.pay r y v := by
  unfold pay
  linarith [f.submod u v,
    mul_le_mul_of_nonneg_left (gap_sup_add_gap_inf x y u v) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (gap_sup_add_gap_inf u v x y) hr.1.le]

lemma pay_join_le (hr : r ∈ Set.Ioc 0 1) (x y u v) :
    f.pay r (x ⊔ y) (u ⊔ v) ≤ f.pay r x u + f.pay r y v :=
  (le_add_of_nonneg_right (f.pay_nonneg hr ..)).trans (f.pay_submod hr ..)

lemma pay_lip (hr : r ∈ Set.Ioc 0 1) (x y u) :
    f.pay r x u ≤ f.pay r y u + rdist x y := by
  have h₁ : gap u x ≤ gap u y + rdist x y := by
    rw [rdist_comm]
    exact (gap_triangle ..).trans (add_le_add le_rfl (gap_le_rdist ..))
  have h₂ : gap x u ≤ rdist x y + gap y u :=
    (gap_triangle ..).trans (add_le_add (gap_le_rdist ..) le_rfl)
  unfold pay
  linarith [mul_le_mul_of_nonneg_left h₁ hr.1.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr.2)]

variable {f} {ε δ : ℝ} {x u : L}

lemma Near.mono (h : f.Near r x u ε) (h' : ε ≤ δ) : f.Near r x u δ :=
  fun w ↦ (h w).trans (add_le_add le_rfl h')

lemma Near.perturb (h : f.Near r x u ε) (hr : r ∈ Set.Ioc 0 1) (y : L) :
    f.Near r y u (ε + 2 * rdist x y) := by
  intro w
  linarith [h w, f.pay_lip hr y x u, f.pay_lip hr x y w, rdist_comm x y]

lemma Near.nonneg (h : f.Near r x u ε) : 0 ≤ ε := by linarith [h u]

/-- Fundamental estimate comparing two strikes. -/
lemma Near.gap_mul_le (hr : r ∈ Set.Ioc 0 1) (h : f.Near r x u ε)
    {s : ℝ} {v : L} (h' : f.Near s x v δ) :
    (s-r) * gap v u ≤ ε + δ := by
  have hs := f.pay_submod hr x x u v
  rw [sup_idem, inf_idem] at hs
  have hv := h' (u ⊓ v)
  rw [f.pay_change r s x v, f.pay_change r s] at hv
  rw [gap, inf_comm v u]
  linarith [h (u ⊔ v)]

end


/-- Left-continuous optimizers as a function of strike. -/
structure Strategy (x : L) (w : ℝ → L) : Prop where
  near (r) (hr : r ∈ Set.Ioc 0 1) : f.Near r x (w r) 0
  leftCont (r) (hr : r ∈ Set.Ioc 0 1) (ε) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] r, rdist (w s) (w r) < ε

namespace Strategy

variable {f} {x : L} {w : ℝ → L} (h : f.Strategy x w) {r : ℝ}
include h

lemma pay_le (hr : r ∈ Set.Ioc 0 1) (u : L) : f.pay r x (w r) ≤ f.pay r x u := by
  simpa using h.near r hr u

/-- Any sufficiently good near-optimizer at a perturbed strike
approximates the chosen optimizer. -/
lemma stable (hr : r ∈ Set.Ioc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] r, ∃ δ : ℝ, 0 < δ ∧ ∀ u, f.Near s x u δ → rdist u (w r) < ε := by
  have hε' : 0 < ε/3 := by linarith
  obtain ⟨a, ha, har⟩ := ((h.leftCont r hr _ hε').and
    (show ∀ᶠ s in 𝓝[<] r, s ∈ Set.Ioo 0 r from Ioo_mem_nhdsLT hr.1)).exists
  filter_upwards [Ioo_mem_nhdsLT har.2] with s hs
  refine ⟨min ((r-s)*(ε/3)) ((s-a)*(ε/3)), lt_min
    (mul_pos (sub_pos.mpr hs.2) hε') (mul_pos (sub_pos.mpr hs.1) hε'), fun u hu ↦ ?_⟩
  have ha' : a ∈ Set.Ioc 0 1 := ⟨har.1, har.2.le.trans hr.2⟩
  have hs' : s ∈ Set.Ioc 0 1 := ⟨har.1.trans hs.1, hs.2.le.trans hr.2⟩
  have h₁ : gap (w r) u ≤ ε/3 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.2)
    exact (hu.gap_mul_le hs' (h.near _ hr)).trans (by rw [add_zero]; exact min_le_left ..)
  have h₂ : gap u (w a) ≤ ε/3 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.1)
    exact ((h.near _ ha').gap_mul_le ha' hu).trans (by rw [zero_add]; exact min_le_right ..)
  rw [rdist]
  linarith [gap_triangle u (w a) (w r), gap_le_rdist (w a) (w r)]

end Strategy

private theorem eq_of_pair_bound (A R : ℝ → ℝ)
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ y ∈ Set.Ioc (0:ℝ) 1,
      A y - A x ≤ (y-x) * (R x - R y)) :
    ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ y ∈ Set.Ioc (0:ℝ) 1, A y = A x := by
  have hn (n : ℕ) : ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ y ∈ Set.Ioc (0:ℝ) 1,
      2^n * (A y - A x) ≤ (y-x) * (R x - R y) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro x hx y hy
      have hz : (x+y)/2 ∈ Set.Ioc (0:ℝ) 1 := by
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      rw [pow_succ]
      linarith only [ih _ hx _ hz, ih _ hz _ hy]
  have hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ y ∈ Set.Ioc (0:ℝ) 1, A y ≤ A x := by
    intro x hx y hy
    by_contra! he
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt
      ((y-x)*(R x - R y) / (A y - A x)) one_lt_two
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp hn').not_ge (hn n _ hx _ hy)
  exact fun _ hx _ hy ↦ le_antisymm (hb _ hx _ hy) (hb _ hy _ hx)


variable {f} in
lemma Strategy.zero {x w} (h : f.Strategy x w) : f.pay 1 x (w 1) = 0 :=
  le_antisymm ((h.pay_le ⟨one_pos, le_rfl⟩ ⊥).trans (f.pay_one_bot x).le)
    (f.pay_nonneg ⟨one_pos, le_rfl⟩ ..)

variable {f} in
lemma Strategy.eq_mul {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
    {g : Fee M} {x w} {y v}
    (h : f.Strategy x w) (h' : g.Strategy y v) {c : ℝ} (hc : 0 ≤ c)
    (e : rk x = rk y * c) (he : ∀ s ∈ Set.Ioc (0:ℝ) 1, rk (w s) = rk (v s) * c)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    f.pay r x (w r) = g.pay r y (v r) * c := by
  rw [← sub_eq_zero]
  refine Eq.trans (eq_of_pair_bound (fun s ↦ f.pay s x (w s) - g.pay s y (v s) * c)
    (fun s ↦ rk (w s)) ?_ 1 ⟨one_pos, le_rfl⟩ _ hr) (by rw [h.zero, h'.zero, zero_mul, sub_self])
  intro a ha b hb
  have h₁ := h.pay_le hb (w a)
  rw [f.pay_change a b x (w a), e] at h₁
  have h₂ := h'.pay_le ha (v b)
  rw [g.pay_change b a y (v b)] at h₂
  rw [he b hb]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]

variable {f} in
lemma Strategy.eq {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
    {g : Fee M} {x w} {y v}
    (h : f.Strategy x w) (h' : g.Strategy y v)
    (e : rk x = rk y) (he : ∀ s ∈ Set.Ioc (0:ℝ) 1, rk (w s) = rk (v s))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    f.pay r x (w r) = g.pay r y (v r) := by
  simpa using h.eq_mul h' zero_le_one (by simpa) (by simpa only [mul_one]) hr

section
variable {a b x y u v : L} {r ε δ : ℝ}

/-- Split any competitor at low-fee separators. -/
lemma pay_clip (hr : r ∈ Set.Ioc 0 1) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) (u : L) :
    f.pay r x (u ⊓ a) + f.pay r y ((u ⊔ a) ⊓ b) ≤
      f.pay r (x ⊔ y) u + f a + f b := by
  have h₁ := f.pay_submod hr (x ⊔ y) a u a
  have h₂ := f.pay_submod hr (y ⊔ a) b (u ⊔ a) b
  rw [pay_self, sup_inf_assoc_of_le y hx,
    (hd.symm.mono_left hy).eq_bot, sup_bot_eq,
    sup_assoc, sup_eq_right.mpr (hx.trans le_sup_right)] at h₁
  rw [pay_self, sup_inf_assoc_of_le a hy, hd.eq_bot, sup_bot_eq] at h₂
  linarith [f.pay_nonneg hr (y ⊔ a ⊔ b) (u ⊔ a ⊔ b)]

variable {f}

lemma Near.clip (h : f.Near r (x ⊔ y) u ε)
    (hr : r ∈ Set.Ioc 0 1) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) :
    f.Near r x (u ⊓ a) (ε + f a + f b) := by
  intro w
  linarith only [f.pay_clip hr hd hx hy u, h (w ⊔ ((u ⊔ a) ⊓ b)),
    f.pay_join_le hr x y w ((u ⊔ a) ⊓ b)]

lemma Near.join (h : f.Near r x u ε) (h' : f.Near r y v δ)
    (hr : r ∈ Set.Ioc 0 1) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) :
    f.Near r (x ⊔ y) (u ⊔ v) (ε + δ + f a + f b) := by
  intro w
  linarith only [f.pay_clip hr hd hx hy w, f.pay_join_le hr x y u v,
    h (w ⊓ a), h' ((w ⊔ a) ⊓ b)]

lemma Near.glue (h : f.Near r x u ε) (h' : f.Near r y v δ)
    (hr : r ∈ Set.Ioc 0 1) (hd : Disjoint a b)
    (hx : x ⊓ a ⊔ x ⊓ b = x) (hy : y ⊓ a ⊔ y ⊓ b = y) :
    f.Near r (x ⊓ a ⊔ y ⊓ b) (u ⊓ a ⊔ v ⊓ b) (ε + δ + 3 * (f a + f b)) := by
  rw [← hx] at h
  rw [← hy, sup_comm] at h'
  exact ((h.clip hr hd inf_le_right inf_le_right).join
    (h'.clip hr hd.symm inf_le_right inf_le_right) hr hd inf_le_right inf_le_right).mono
      (by apply le_of_eq; ring)

end

end OAI.Optimization.Langlands.Fee
