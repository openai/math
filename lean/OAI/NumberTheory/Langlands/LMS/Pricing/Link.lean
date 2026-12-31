module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Score
public import OAI.NumberTheory.Langlands.LMS.Pricing.Desk.Proceed
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# A comparison criterion

For the pricing kernel on a desk we compare an input and a split target.
The comparison lemma will be needed for one kernel at a time, with
arbitrary references split on the same two components, and assuming
an upper bound on the input rate over ticks.

Reduce supermodularity to this criterion, using an LMS grading formula
(the shear link).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology
universe u
namespace OAI.NumberTheory.Langlands.LMS.Pricing

open Height

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {G : LMS C}
  {A B : Row C}

/-- The input has the same tick pairing and translated asymptotics
as a split output. Our tick sign starts low. -/
structure Link (h : A.Same B) (x y : G h.sum) : Prop where
  split : ∃ a b, y = G.sum h a b
  pair : pairing x (tick h (-1)) = pairing y (tick h (-1))
  limit : Tendsto (fun t => dist (push t x (tick h (-1))) (push t y (tick h (-1))))
    atTop (𝓝 0)

def ShearLink (G : LMS C) : Prop :=
  ∀ {A} (a b : G A), ∃ e,
    Link .rfl (G.act e (G.sum .rfl a b)) (G.sum .rfl (a ⊔ b) (a ⊓ b)) ∧
    ∀ (L : LMS C) (z : L A), L.act e (L.sum .rfl z z) = L.sum .rfl z z

namespace Desk

variable (D : Desk G I)

def pot (s : Finset I) (z : ∀ i, D.L i A) (x : G A) :=
  (home G).J x (D.p A) + charge D.n D.R s z x

def Block (h : A.Same B) (z : ∀ i, D.L i h.sum) : Prop :=
  ∀ i, ∃ a b, z i = (D.L i).sum h a b

private theorem cancel_dim {c : ℝ} (hc : 0 < c) {a b : EReal}
    (h : (c : EReal) * a ≤ ↑c * b) : a ≤ b := by
  have := mul_le_mul_of_nonneg_left h (EReal.coe_pos.mpr (inv_pos.mpr hc)).le
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one,
    one_mul] using this

variable [G.Cone] [JTheory.{u}]

private theorem extend_block {s t : Finset I} (hst : s ⊆ t) {h : A.Same B}
    {z} (hz : D.Block h z) :
    ∃ w, D.Block h w ∧ ∀ x, D.pot s z x = D.pot t w x := by
  classical
  let w (i) := if i ∈ s then z i else 0
  refine ⟨w, ?_, ?_⟩
  · intro i
    unfold w
    split
    · exact hz i
    · exact ⟨0, 0, ((D.L i).sum_zero_zero h).symm⟩
  · intro x
    unfold pot charge
    congr 1
    refine Eq.trans ?_ (Finset.sum_subset hst ?_)
    · exact Finset.sum_congr rfl fun i hi => by rw [show w i = z i from ite_eq_left hi]
    · intro i _ hi
      rw [show w i = 0 from ite_eq_right hi, (D.R i).laws.J_zero_right, mul_zero]

variable [G.Pure] [PushLaws G]

def Criterion : Prop :=
  ∀ {s}, D.base ⊆ s → ∀ {A B} {h : Row.Same A B} {x y : G h.sum}, Link h x y →
    (∃ c, ∀ t, D.rate s x (tick h t) ≤ c) →
    ∀ {z}, D.Block h z →
    (D.kernel s).Compare h x y (D.pot s z x - D.pot s z y)

variable [Geometry G] (M : D.range.Model)
    (comp : D.Criterion) (s : Finset I)

include comp in
private theorem compare_price
    {h : A.Same B} {x y : G h.sum} (link : Link h x y)
    {z} (hz : D.Block h z) :
    M.price y + ↑(D.pot s z x - D.pot s z y) ≤ M.price x := by
  classical
  by_cases hx : M.price x = ⊤
  · exact le_top.trans_eq hx.symm
  obtain ⟨a, b, hy⟩ := link.split
  refine M.price_compare hy ?_
  rintro ⟨t, ht⟩
  have hst := Finset.subset_union_right (s₁ := s) (s₂ := t)
  let j : {u // D.base ⊆ u} := ⟨s ∪ t, ht.trans hst⟩
  refine ⟨j, D.mono ht hst, ?_⟩
  obtain ⟨w, hw, eq⟩ := D.extend_block (Finset.subset_union_left (s₂ := t)) hz
  rw [eq, eq]
  refine comp j.2 link ⟨(M.price x).toReal, fun t => ?_⟩ hw
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx (M.ne_bot x)]
  exact M.fee_le j x (tick_split ..)

def net (z : ∀ i, D.L i A) (x : G A) :=
  D.d M x + ↑(charge D.n D.R s z x)

theorem net_act (z : ∀ i, D.L i A) (e : A.Iso B) (x : G A) :
    D.net M s (fun i => (D.L i).act e (z i)) (G.act e x) = D.net M s z x := by
  rw [net, net, d_act, charge_act]

private theorem net_pair (z : ∀ i, D.L i A) (x y : G A) :
    ↑(Row.Same.refl A).sum.dim *
        D.net M s (fun i => (D.L i).sum .rfl (z i) (z i)) (G.sum .rfl x y) =
      ↑A.dim * (D.net M s z x + D.net M s z y) := by
  unfold net
  rw [coe_distrib (Row.dim_pos _).le, d_sum, ← EReal.coe_mul, charge_sum,
    ← mul_add A.dim, EReal.coe_mul, ← coe_distrib A.dim_pos.le,
    ← coe_distrib A.dim_pos.le, EReal.coe_add, add_add_add_comm]

include comp

private theorem compare_net
    {h : A.Same B} {x y : G h.sum} (link : Link h x y)
    {z} (hz : D.Block h z) :
    D.net M s z x ≤ D.net M s z y := by
  have eq w : D.net M s z w = -M.price w + ↑(D.pot s z w) := by
    rw [net, d, add_assoc, pot, EReal.coe_add]
  rw [eq, eq]
  have le := EReal.neg_le_neg_iff.mpr (D.compare_price M comp s link hz)
  refine (add_le_add le le_rfl).trans ?_
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, neg_sub, sub_add_cancel]

theorem success (shear : ShearLink G) (curve : CurveLaw G) : D.Success M := by
  refine ⟨curve, ?_⟩
  intro A s z a b
  suffices D.net M s z a + D.net M s z b ≤ D.net M s z (a ⊔ b) + D.net M s z (a ⊓ b) from this
  obtain ⟨e, he, diag⟩ := shear a b
  apply cancel_dim A.dim_pos
  rw [← net_pair, ← net_pair, ← net_act (e := e)]
  simp only [diag]
  exact mul_le_mul_of_nonneg_left (D.compare_net M comp s he (fun _ => ⟨_, _, rfl⟩))
    (EReal.coe_pos.mpr (Row.dim_pos _)).le

end Desk
end OAI.NumberTheory.Langlands.LMS.Pricing

/-!
# Survival of a comparison

Break the comparison score into contributions of individual nodes
(generic and local). Each node has a share of the fee and a share of
the comparison target. It must show that the target lower bound on
its fee difference, at late ticks, survives perturbations in the test.
Do this via a robustness penalty that is itself a score, i.e. it
must pass through averages and spectators.
-/

namespace OAI.NumberTheory.Langlands.LMS.Pricing

open Height
variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {G : LMS C} {A B : Row C}

abbrev Share (G : LMS C) := ∀ {A}, G A → G A → ℝ

def Score.join (e : Score G) (c : ℝ) (f : Score G) : Score G where
  s x y m := e.s x y m + c * f.s x y m
  mul x y u m n hm hn := by rw [e.mul _ _ _ hm hn, f.mul _ _ _ hm hn]
  sum h x y z w m n hm hn := by
    rw [mul_add, mul_left_comm _ c, e.sum _ _ _ _ _ hm hn, f.sum _ _ _ _ _ hm hn]
    ring

def Survives (h : A.Same B) (x y : G h.sum)
    (f : Share G) (p : G h.sum → ℝ) : Prop :=
  ∀ (r), 0 ≤ r → ∀ (ε), 0 < ε → ∃ e : Score G,
    (∃ b, ∀ m, e.s x y m ≤ b) ∧
    (∀ {D} (u v m n : G D), dist m n ≤ r →
      f u m - f v m - e.s u v m ≤ f u n - f v n + ε) ∧
    (∀ᶠ t : ℝ in atTop, p x - p y - ε ≤
      f x (tick h (-t)) - f y (tick h (-t)) - e.s x y (tick h (-t)))

variable {h : A.Same B} {x y : G h.sum}

theorem Survives.join {f g : Share G} {p q : G h.sum → ℝ}
    (hf : Survives h x y f p) (hg : Survives h x y g q)
    {c : ℝ} (hc : 0 < c)
    {f' : Share G} {p' : G h.sum → ℝ}
    (ef : ∀ {D} (u m : G D), f' u m = f u m + c * g u m)
    (ep : ∀ u, p' u = p u + c * q u) :
    Survives h x y f' p' := by
  intro r hr ε he
  obtain ⟨e, ⟨a, ha⟩, er, et⟩ := hf r hr _ (half_pos he)
  obtain ⟨d, ⟨b, hb⟩, dr, dt⟩ := hg r hr _ (div_pos (half_pos he) hc)
  have eq : c * (ε / 2 / c) = ε / 2 := mul_div_cancel₀ _ hc.ne'
  refine ⟨e.join c d, ⟨a + c * b, fun m => add_le_add (ha m)
    (mul_le_mul_of_nonneg_left (hb m) hc.le)⟩, ?_, ?_⟩
  · intro D u v m n hmn
    simp only [ef, Score.join]
    linarith only [er u v m n hmn, mul_le_mul_of_nonneg_left (dr u v m n hmn) hc.le, eq]
  · filter_upwards [et, dt] with t et dt
    simp only [ef, ep, Score.join]
    linarith only [et, mul_le_mul_of_nonneg_left dt hc.le, eq]

namespace Desk

variable (D : Desk G I) (s : Finset I)

def core (u m : G A) :=
  (home G).J u (D.p A) - (home G).J u (D.edge s m)

theorem combine
    (z : ∀ i, D.L i h.sum)
    (gen : Survives h x y (D.core s) (fun u => (home G).J u (D.p _)))
    (loc : ∀ i ∈ s, Survives h x y
      (fun u m => (D.R i).J u (D.R i m)) (fun u => (D.R i).J u (z i))) :
    Survives h x y (D.rate s) (D.pot s z) := by
  classical
  suffices ∀ t ⊆ s, Survives h x y
      (fun u m => D.core s u m + charge D.n D.R t (D.refs m) u)
      (D.pot t z) from this s (Finset.Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    unfold pot
    simpa only [charge, Finset.sum_empty, add_zero] using gen
  | @insert i t hi ih =>
    intro hsub
    obtain ⟨his, hts⟩ := Finset.insert_subset_iff.mp hsub
    refine (ih hts).join (loc i his) (D.pos i) ?_ ?_
    · intro A u m
      rw [charge, charge, Finset.sum_insert hi, add_assoc, add_comm (D.n i * _)]
      rfl
    · intro u
      rw [pot, pot, charge, charge, Finset.sum_insert hi, add_assoc, add_comm (D.n i * _)]

def extra (i : I) (u m : G A) :=
  (D.R i).J u (D.R i m) - pairing u m

variable [JTheory.{u}] [G.Cone]

private theorem floor (u : G A) :
    ∃ b, (∀ m, b ≤ D.rate s u m) ∧
      ∀ i ∈ s, ∀ m, D.n i * D.extra i u m ≤ D.rate s u m - b := by
  let b := (home G).J u (D.p A) - dist u 0 * dist (D.p A) 0
  have nonneg (m) (i) : 0 ≤ D.n i * D.extra i u m :=
    mul_nonneg (D.pos i).le (sub_nonneg.mpr ((D.R i).laws.pairing_le ..))
  have hd (m) : ∑ i ∈ s, D.n i * D.extra i u m ≤ D.rate s u m - b := by
    have := (home G).laws.J_lip_right u (D.edge s m) (dilate (D.w s) m)
    rw [home_eq u (dilate ..), pairing_dilate_right _ _ (D.nonneg s),
      show dist (D.edge s m) _ = _ from dist_coneAdd_right ..] at this
    rw [rate, charge]
    simp only [extra, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, refs]
    unfold b
    rw [← w]
    linarith only [this]
  refine ⟨b, fun m => sub_nonneg.mp ((Finset.sum_nonneg
    (fun i _ => nonneg m i)).trans (hd m)), ?_⟩
  intro i hi m
  exact (Finset.single_le_sum (fun j _ => nonneg m j) hi).trans (hd m)

theorem bounded_extra {i} (hi : i ∈ s) (u : G h.sum)
    (bound : ∃ c, ∀ t, D.rate s u (tick h t) ≤ c) :
    ∃ b, ∀ t, D.extra i u (tick h t) ≤ b := by
  obtain ⟨b, _, hb⟩ := D.floor s u
  obtain ⟨c, hc⟩ := bound
  exact ⟨(c - b) / D.n i, fun t => (le_div_iff₀' (D.pos i)).mpr
    ((hb i hi _).trans (sub_le_sub (hc t) le_rfl))⟩

variable [PushLaws G]

theorem rate_tick (link : Link h x y) (t) : D.rate s y (tick h t) = 0 := by
  obtain ⟨a, b, rfl⟩ := link.split
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [tick, D.rate_sum, D.rate_step, D.rate_zero, D.rate_zero]
  ring

variable [G.Pure]

private def diff : Score G where
  s u v m := D.rate s u m - D.rate s v m
  mul u v z m n _ _ := by rw [rate_mul, rate_mul, add_sub_add_right_eq_sub]
  sum h u v r z m n _ _ := by rw [mul_sub, rate_sum, rate_sum]; ring

theorem compare (link : Link h x y) {p} (sur : Survives h x y (D.rate s) p) :
    (D.kernel s).Compare h x y (p x - p y) where
  zero _ := D.rate_zero_left ..
  robust := by
    intro r hr ε he
    obtain ⟨e, ⟨a, ha⟩, rob, late⟩ := sur r hr ε he
    obtain ⟨b, hb, _⟩ := D.floor s x
    obtain ⟨t, ht⟩ := late.exists
    refine ⟨(D.diff s).join (-1) e, ?_, ⟨b - a, ?_⟩, -t, ?_⟩
    · intro A u v m n _ _ hmn
      simp only [Score.join, diff, neg_one_mul, ← sub_eq_add_neg]
      exact rob u v m n hmn
    · intro t
      simp only [Score.join, diff, neg_one_mul, ← sub_eq_add_neg, rate_tick D s link, sub_zero]
      exact sub_le_sub (hb _) (ha _)
    · simpa only [Score.join, diff, neg_one_mul, ← sub_eq_add_neg] using ht

end Desk
end OAI.NumberTheory.Langlands.LMS.Pricing
