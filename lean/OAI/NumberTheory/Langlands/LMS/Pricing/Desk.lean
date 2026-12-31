module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Kernel
public import OAI.NumberTheory.Langlands.LMS.Height.Adjust
public import OAI.NumberTheory.Langlands.LMS.MaxAPI
public import OAI.NumberTheory.Langlands.LMS.Solar.Sun
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# The budget kernel

The charge on a split test m has the form
`pair x H - pair x (H + W m) + charge x (R m)`
where H is a section, W total weight. This file sets up the charge as
a pricing kernel and checks monotonicity in the support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

open Height
universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {G : LMS C}
  {A B : Row C}

def push (w : ℝ) (x m : G A) := coneAdd x (dilate w m)

/-- Structural laws needed for adding a weighted point. -/
class PushLaws (G : LMS C) : Prop where
  rank {A : Row C} {w : ℝ} (hw : 0 ≤ w) (x m : G A) : rk (push w x m) = rk x + w * rk m
  step {A : Row C} {w : ℝ} (hw : 0 ≤ w) (x m : G A) (t : ℝ) :
    push w x (shift m t) = shift (push w x m) (w * t)
  act {A B : Row C} (e : Row.Iso A B) (w : ℝ) (x m : G A) :
    push w (G.act e x) (G.act e m) = G.act e (push w x m)
  sum {A B : Row C} (h : Row.Same A B) (w : ℝ) (x m : G A) (y b : G B) :
    push w (G.sum h x y) (G.sum h m b) = G.sum h (push w x m) (push w y b)
  mul {A B : Row C} (w : ℝ) (x m : G A) (y b : G B) :
    push w (G.mul x y) (G.mul m b) = G.mul (push w x m) (push w y b)

structure Desk (G : LMS C) (I : Type*) where
  n : I → ℝ
  pos (i) : 0 < n i
  L : I → LMS C
  R : ∀ i, G.Solar (L i)
  p : G.Section
  base : Finset I
  cases : p = 0 ∨ base.Nonempty ∧ (∀ i, i ∈ base)

abbrev home (G : LMS C) := Solar.refl G

theorem home_eq [JTheory.{u}] [G.Cone] (x y : G A) :
    (home G).J x y = pairing x y :=
  (home G).laws.J_of_cone ..

theorem solar_zero {T : LMS C} (R : G.Solar T) (A : Row C) : R (0 : G A) = 0 := by
  rw [← dist_eq_zero, R.dist_zero, dist_self]

namespace Desk

variable (D : Desk G I) (s : Finset I)

def w := ∑ i ∈ s, D.n i

theorem nonneg : 0 ≤ D.w s := Finset.sum_nonneg fun i _ => (D.pos i).le

def refs (m : G A) (i : I) := D.R i m

theorem refs_act (e : A.Iso B) (m : G A) :
    D.refs (G.act e m) = fun i => (D.L i).act e (D.refs m i) :=
  funext fun i => (D.R i).map_act ..

theorem refs_sum (h : A.Same B) (m : G A) (b : G B) :
    D.refs (G.sum h m b) = fun i => (D.L i).sum h (D.refs m i) (D.refs b i) :=
  funext fun i => (D.R i).map_sum ..

theorem refs_mul (m : G A) (b : G B) :
    D.refs (G.mul m b) = fun i => (D.L i).mul (D.refs m i) (D.refs b i) :=
  funext fun i => (D.R i).map_mul ..

def edge (m : G A) := push (D.w s) (D.p A) m

def rate (x m : G A) :=
  (home G).J x (D.p A) - (home G).J x (D.edge s m) +
    charge D.n D.R s (D.refs m) x

section Basic
variable [JTheory.{u}] [G.Cone]

theorem level_refs (m : G A) : level D.n s (D.refs m) = D.w s * rk m := by
  rw [level, w, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [refs, (D.R i).laws.rank]

theorem rate_zero (x : G A) : D.rate s x 0 = 0 := by
  rw [rate, edge, push, dilate_zero, coneAdd_zero, sub_self, zero_add, charge]
  exact Finset.sum_eq_zero fun i _ => by rw [refs, solar_zero, (D.R i).laws.J_zero_right, mul_zero]

theorem rate_zero_left (m : G A) : D.rate s 0 m = 0 := by
  rw [rate, (home G).laws.J_zero_left, (home G).laws.J_zero_left,
    charge_zero, sub_self, add_zero]

theorem rate_dilate (x m : G A) {t : ℝ} (ht : 0 ≤ t) :
    D.rate s (dilate t x) m = t * D.rate s x m := by
  rw [rate, rate, (home G).laws.J_dilate _ _ ht, (home G).laws.J_dilate _ _ ht,
    charge_dilate _ _ _ _ _ ht, mul_add, mul_sub]

private theorem lip (x y m : G A) :
    D.rate s x m - D.rate s y m ≤ (2 * D.w s) * dist x y * dist m 0 := by
  have generic := (home G).laws.J_quad x y (D.p A) (D.edge s m)
  have hd : dist (D.p A) (D.edge s m) = D.w s * dist m 0 := by
    rw [dist_comm, edge, push, dist_coneAdd_left, dist_dilate_zero m (D.nonneg s)]
  rw [hd] at generic
  have localSum :
      charge D.n D.R s (D.refs m) x - charge D.n D.R s (D.refs m) y ≤
        D.w s * (dist x y * dist m 0) := by
    rw [charge, charge, ← Finset.sum_sub_distrib, w, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, ← (D.R i).dist_zero m]
    exact mul_le_mul_of_nonneg_left ((D.R i).laws.J_lip_left ..) (D.pos i).le
  unfold rate
  linarith only [generic, localSum]

theorem neutral (h : D.p = 0) (x m : G A) :
    D.rate s x m = ∑ i ∈ s, D.n i * ((D.R i).J x (D.R i m) - pairing x m) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [rate, edge, h, Section.zero_apply, (home G).laws.J_zero_right, push, coneAdd_comm, coneAdd_zero,
    home_eq, pairing_dilate_right _ _ (D.nonneg s), zero_sub, neg_add_eq_sub]
  rfl

end Basic

variable [PushLaws G]

theorem edge_sum (h : A.Same B) (m : G A) (b : G B) :
    D.edge s (G.sum h m b) = G.sum h (D.edge s m) (D.edge s b) := by
  unfold edge
  rw [D.p.sum, PushLaws.sum]

theorem edge_mul (m : G A) (b : G B) :
    D.edge s (G.mul m b) = G.mul (D.edge s m) (D.edge s b) := by
  unfold edge
  rw [D.p.mul, PushLaws.mul]

theorem rank_edge (m : G A) :
    rk (D.edge s m) = rk (D.p A) + D.w s * rk m :=
  PushLaws.rank (D.nonneg s) _ _

variable [JTheory.{u}] [G.Cone]

theorem rate_sum (h : A.Same B) (x m : G A) (y b : G B) :
    h.sum.dim * D.rate s (G.sum h x y) (G.sum h m b) =
      A.dim * D.rate s x m + B.dim * D.rate s y b := by
  unfold rate
  rw [D.p.sum, edge_sum, refs_sum, mul_add, mul_sub,
    (home G).laws.J_sum, (home G).laws.J_sum, charge_sum]
  ring

theorem rate_act (e : A.Iso B) (x m : G A) :
    D.rate s (G.act e x) (G.act e m) = D.rate s x m := by
  unfold rate edge
  rw [← D.p.act e, PushLaws.act, (home G).laws.J_act, (home G).laws.J_act,
    refs_act, charge_act]

theorem rate_step (x m : G A) (t : ℝ) :
    D.rate s x (shift m t) = D.rate s x m := by
  have he : charge D.n D.R s (D.refs (shift m t)) x =
      charge D.n D.R s (D.refs m) x + D.w s * t * rk x := by
    rw [charge, charge, w, mul_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [refs, refs, (D.R i).map_shift, (D.R i).laws.J_shift_right, mul_add]
  unfold rate edge
  rw [PushLaws.step (D.nonneg s), (home G).laws.J_shift_right, he]
  ring

variable [G.Pure]

theorem rate_mul (x m : G A) (y b : G B) :
    D.rate s (G.mul x y) (G.mul m b) = D.rate s x m + D.rate s y b := by
  unfold rate
  rw [D.p.mul, edge_mul, refs_mul, (home G).laws.J_mul, (home G).laws.J_mul,
    charge_mul, level_refs, level_refs, rank_edge, rank_edge]
  ring

def kernel : Kernel G where
  fee := D.rate s
  zero := D.rate_zero s
  mul x y _ _ _ _ := D.rate_mul s x _ y _
  act e x _ _ := D.rate_act s e x _
  L := 2 * D.w s
  lip x y m _ := by
    have := D.lip s x y (shift m (-rk m))
    rw [rate_step, rate_step] at this
    exact this

theorem mono {s t : Finset I} (hs : D.base ⊆ s) (hst : s ⊆ t) :
    D.kernel s ≤ D.kernel t := by
  intro A x m _
  change D.rate s x m ≤ D.rate t x m
  rcases D.cases with h | ⟨_, hall⟩
  · rw [D.neutral _ h, D.neutral _ h]
    exact Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
      mul_nonneg (D.pos i).le (sub_nonneg.mpr ((D.R i).laws.pairing_le x m))
  · have : s = t := Finset.Subset.antisymm hst (fun i _ => hs (hall i))
    exact this ▸ le_rfl

def range : Range G {s // D.base ⊆ s} where
  k s := D.kernel s.1
  nonempty := ⟨⟨D.base, Finset.Subset.refl _⟩⟩
  directed := by
    classical
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    have ls := Finset.subset_union_left (s₁ := s) (s₂ := t)
    exact ⟨⟨s ∪ t, Finset.Subset.trans hs ls⟩, D.mono hs ls,
      D.mono ht Finset.subset_union_right⟩

theorem open_book [Geometry G] {q : Quotes G} (hq : q.Budget D.n D.R D.p D.base) :
    ∃ M : D.range.Model, ∀ {A} (x : G A) (c : ℝ), q.cap x c → M.price x ≤ c := by
  refine D.range.exists_model q.cap (fun _ => q.split) (fun _ _ _ _ => q.mul) ?_
  rintro A x c hx ⟨s, hs⟩ m hm
  change D.rate s x m ≤ c
  rw [rate, home_eq, home_eq]
  exact hq.bound hx hm s hs

end Desk
end OAI.NumberTheory.Langlands.LMS.Pricing
