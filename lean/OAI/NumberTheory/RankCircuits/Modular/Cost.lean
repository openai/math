module

public import OAI.NumberTheory.RankCircuits.Modular.Additivity
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

namespace Separation

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope Filter

variable {S X Y : Type} [Finite X] [Finite Y]
  {L : Layout S X} {M : Layout S Y} {t t' : X → ℚ} {u : Y → ℚ}
  {x y z w : Obj ℚ S}

abbrev item (L : Layout S X) (t : X → ℚ) : Obj ℚ S := (Raw.of L t).obj

lemma item_mul (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (u : Y → ℚ) :
    item L t * item M u = item (L.prod M) (tmul t u) := rfl

variable [Finite S] [Nonempty S]

def Pre : Obj ℚ S → Obj ℚ S → Prop :=
  Quotient.lift₂ (fun r s : Raw ℚ S => Comparison r.lay r.val s.lay s.val) (by
    intro r s r' s' f g
    change Raw.Rel r r' at f
    change Raw.Rel s s' at g
    exact propext
      ⟨fun h => (Comparison.of_res f.res).trans (h.trans (Comparison.of_res g.symm.res)),
       fun h => (Comparison.of_res f.symm.res).trans (h.trans (Comparison.of_res g.res))⟩)

namespace Pre

lemma obj {r s : Raw ℚ S} :
    Pre r.obj s.obj ↔ Comparison r.lay r.val s.lay s.val := Iff.rfl

lemma item_iff : Pre (item L t) (item M u) ↔ Comparison L t M u := Iff.rfl

lemma trans (h : Pre x y) (h' : Pre y z) : Pre x z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact obj.mpr ((obj.mp h).trans (obj.mp h'))

lemma mul (h : Pre x y) (h' : Pre z w) : Pre (x*z) (y*w) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction z using Obj.induct; induction w using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj, obj]
  exact (obj.mp h).tmul (obj.mp h')

lemma res (h : y.Res x) : Pre x y := by
  induction x using Obj.induct; induction y using Obj.induct
  exact obj.mpr (Comparison.of_res (Obj.res_obj.mp h))

lemma refl (x : Obj ℚ S) : Pre x x := res (Obj.Res.refl x)

end Pre

structure UnitData (S : Type) [Finite S] where
  raw : Raw ℚ S
  whole : ∀ x, Whole (raw.val x)
  unit : ∃ x, raw.val x = 1
  label : raw.obj.Res (item (Layout.shared id Bool) (shared S Bool ℚ))

namespace UnitData

variable (d : UnitData S) {n m : ℕ}

omit [Nonempty S] in
lemma ne : d.raw.obj ≠ 0 := by
  obtain ⟨x,hx⟩ := d.unit
  intro e
  rw [Raw.obj_zero.mp e] at hx
  exact zero_ne_one hx

lemma step (h : n ≤ m) : Pre (d.raw.obj ^ n) (d.raw.obj ^ m) := by
  induction m, h using Nat.le_induction with
  | base => exact Pre.refl _
  | succ m h ih =>
    rw [pow_succ]
    simpa only [mul_one] using ih.mul (Pre.res (Obj.Res.one d.ne))

lemma add (h : Pre (item L t) (d.raw.obj ^ n)) (h' : Pre (item L t') (d.raw.obj ^ n)) :
    Pre (item L (t+t')) (d.raw.obj ^ (n+1)) := by
  rw [pow_succ]
  refine Pre.trans ?_ ((Pre.refl _).mul (Pre.res d.label))
  rw [← Raw.power_obj] at h h' ⊢
  change Pre _ (item (d.raw.lay.pow n) (tpow d.raw.val n)) at h h'
  change Pre _ (item (d.raw.lay.pow n) (tpow d.raw.val n) * _)
  rw [item_mul, Pre.item_iff]
  obtain ⟨x,hx⟩ := d.unit
  exact comparison_add (Pre.item_iff.mp h) (Pre.item_iff.mp h')
    (fun _ => Whole.prod (fun _ _ => d.whole _)) ⟨fun _ => x, by simp [hx]⟩

lemma cofinal (x : Obj ℚ S) : ∃ n : ℕ, Pre x (d.raw.obj ^ n) := by
  classical
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  let a (i j : r.X) := (if j = i then (1 : ℚ) else 0) * r.val i
  have e : r.val = ∑ i, a i := by
    funext j
    simp [a, Finset.sum_apply]
  have p (i) : r.lay.Pure (a i) :=
    (Layout.pure_eq r.lay.local_id (r.lay.local_const _ i)).mul (r.lay.pure_const _)
  have h (s : Finset r.X) :
      Pre (item r.lay (∑ i ∈ s, a i)) (d.raw.obj ^ (s.card + 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, show item r.lay 0 = 0 from Raw.obj_zero.mpr rfl]
      exact Pre.res (Obj.Res.zero _)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      refine d.add ?_ ih
      refine Pre.trans ?_ (d.step (show 1 ≤ s.card + 1 by omega))
      rw [pow_one]
      exact Pre.res (Obj.Res.pure (r := Raw.of r.lay (a i)) d.ne (p i))
  refine ⟨(Finset.univ (α := r.X)).card + 1, ?_⟩
  change Pre (item r.lay r.val) _
  rw [e]
  exact h Finset.univ

open scoped Classical

def need (x : Obj ℚ S) : ℕ := Nat.find (d.cofinal x)

lemma need_le : d.need x ≤ n ↔ Pre x (d.raw.obj ^ n) :=
  ⟨fun h => (Nat.find_spec (d.cofinal x)).trans (d.step h), Nat.find_min' (d.cofinal x)⟩

lemma need_spec (x : Obj ℚ S) : Pre x (d.raw.obj ^ d.need x) := d.need_le.mp le_rfl

def cost (x : Obj ℚ S) : ℝ := 2 ^ d.need x

lemma cost_nonneg (x : Obj ℚ S) : 0 ≤ d.cost x := by unfold cost; positivity

lemma cost_one : d.cost 1 = 1 := by
  have : d.need 1 ≤ 0 := d.need_le.mpr (by rw [pow_zero]; exact Pre.refl _)
  rw [cost, Nat.eq_zero_of_le_zero this, pow_zero]

lemma cost_bound : d.cost x ≤ 2 ^ n ↔ Pre x (d.raw.obj ^ n) := by
  rw [cost, pow_le_pow_iff_right₀ one_lt_two, d.need_le]

lemma cost_mono (h : Pre x y) : d.cost x ≤ d.cost y :=
  d.cost_bound.mpr (h.trans (d.need_spec y))

lemma cost_mul (x y : Obj ℚ S) : d.cost (x*y) ≤ d.cost x * d.cost y := by
  unfold cost
  rw [← pow_add]
  apply d.cost_bound.mpr
  rw [pow_add]
  exact (d.need_spec x).mul (d.need_spec y)

lemma cost_add (L : Layout S X) (t t' : X → ℚ) :
    d.cost (item L (t+t')) ≤ 2*d.cost (item L t) + 2*d.cost (item L t') := by
  apply (d.cost_bound.mpr (d.add
    (d.need_le.mp (le_max_left _ _)) (d.need_le.mp (le_max_right _ _)))).trans
  rw [pow_succ']
  rcases le_total (d.need (item L t)) (d.need (item L t')) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (mul_nonneg zero_le_two (d.cost_nonneg _))
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (d.cost_nonneg _))

end UnitData

/-- Extracted functional in the case where it vanishes at zero. -/
structure Point (S : Type) [Finite S] [Nonempty S] where
  q : Obj ℚ S →* ℝ
  nonneg (x : Obj ℚ S) : 0 ≤ q x
  zero : q 0 = 0
  mono {x y : Obj ℚ S} : Pre x y → q x ≤ q y
  binary {X : Type} [Finite X] (L : Layout S X) (t t' : X → ℚ) :
    q (item L (t+t')) ≤ 4 * max (q (item L t)) (q (item L t'))

theorem separate (d : UnitData S) (x : Obj ℚ S) {k : ℕ} (hk : 0 < k) :
    (∀ᶠ n : ℕ in atTop, Pre (x ^ n) (d.raw.obj ^ (k*n))) ∨
    ∃ p : Point S, p.q d.raw.obj ≤ 2 ∧ 2 ^ k ≤ p.q x := by
  obtain ⟨q,hq,hg⟩ := OrbitCone.extract d.cost_nonneg d.cost_one
    (fun z => ⟨_, d.cost_mul z⟩) x
  rcases lt_or_ge (q x) (2 ^ k) with h | h
  · left
    exact (hg _ h).mono fun n hn =>
      d.cost_bound.mp (by rw [pow_mul]; exact hn.le)
  right
  have hzero : q 0 = 0 := by
    by_contra hz
    have e : q x = 1 :=
      mul_right_cancel₀ hz (by rw [← map_mul, mul_zero, one_mul])
    exact (one_lt_pow₀ one_lt_two hk.ne').not_ge (e ▸ h)
  refine ⟨⟨q, hq.nonneg d.cost_nonneg, hzero, fun h =>
    hq.le (fun z => d.cost_mono (h.mul (Pre.refl z))), ?_⟩, ?_, h⟩
  · intro X _ L t t'
    have hc (z : Obj ℚ S) :
        d.cost (item L (t+t') * z) ≤
          2*d.cost (item L t * z) + 2*d.cost (item L t' * z) := by
      obtain ⟨r,rfl⟩ := z.exists_rep
      rw [show r.obj = item r.lay r.val from rfl, item_mul, item_mul, item_mul,
        show tmul (t+t') r.val = tmul t r.val + tmul t' r.val from
          funext (fun _ => add_mul ..)]
      exact d.cost_add _ _ _
    have ha := hq 1 (fun _ : Bool => 2) (item L (t+t'))
      (fun i => if i then item L t else item L t') (fun z => by simpa using hc z)
    simp only [one_mul, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at ha
    rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
    exact ha.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two)
      (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two))
  · have hh : d.cost d.raw.obj ≤ 2 := by
      rw [← pow_one (2 : ℝ), d.cost_bound, pow_one]
      exact Pre.refl _
    exact (hq.bound (map_one q) (d.cost_mul _)).trans hh

end Separation
end OAI.NumberTheory.RankCircuits.Modular
