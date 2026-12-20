module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.BigOperators.WithTop
public import OAI.RingTheory.Grading.Coaction
public import OAI.RingTheory.LogValuation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Associated graded ring of a valuation

Here `v : LogValuation A Γ` need not be faithful.

* `v.AssociatedGraded`: associated graded ring, an integral domain.
* `v.grading : Grading Γ v.AssociatedGraded`.
* `v.principalSymbol x : v.AssociatedGraded`: multiplicative symbol.
* `v.initialForm d x : v.AssociatedGraded`: initial form at a given degree (zero if not exactly that degree).
* `v.gradedAddLift`, `v.gradedLift`: universal properties.
* `Algebra k v.AssociatedGraded` given `[v.Trivial k]`.

We construct the ring as a quotient of a Rees subring. The construction details are hidden
outside this module.
-/

public noncomputable section

namespace OAI.RingTheory.LogValuation

variable {A Γ : Type*} [CommRing A] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : LogValuation A Γ) {x y : A} {d e : Γ}

open AddMonoidAlgebra

/-! ## Rees ring construction -/

private theorem singleBound (hx : v x ≤ d) (e : Γ) : v ((single d x).coeff e) ≤ e := by
  rw [coeff_single, Finsupp.single_apply]
  split
  · rename_i h; exact h ▸ hx
  · rw [v.map_zero]; exact bot_le

private def rees : Subring (AddMonoidAlgebra A Γ) where
  carrier := {p | ∀ d, v (p.coeff d) ≤ d}
  zero_mem' := by intro; simp
  add_mem' hp hq d := v.map_add_le (hp d) (hq d)
  neg_mem' {p} hp d := by simpa using hp d
  one_mem' := v.singleBound (d := 0) v.map_one.le
  mul_mem' {p q} hp hq d := by
    rw [coeff_mul_apply_right, Finsupp.sum]
    refine v.map_sum_le fun e _ => ?_
    rw [v.map_mul]
    refine (add_le_add (hp _) (hq e)).trans ?_
    rw [← WithBot.coe_add, neg_add_cancel_right]

private def strict : Ideal v.rees where
  carrier := {p | ∀ d, v (p.val.coeff d) < d}
  zero_mem' d := by simp
  add_mem' hp hq d := v.map_add_lt (hp d) (hq d)
  smul_mem' p q hq d := by
    change v ((p.val * q.val).coeff d) < d
    rw [coeff_mul_apply_right, Finsupp.sum]
    refine v.map_sum_lt WithBot.coe_ne_bot fun e _ => ?_
    rw [v.map_mul]
    refine (add_le_add_left (p.property _) _).trans_lt ?_
    refine (WithBot.add_lt_add_left WithBot.coe_ne_bot (hq e)).trans_le ?_
    rw [← WithBot.coe_add, neg_add_cancel_right]

/-- Associated graded ring. -/
def AssociatedGraded := v.rees ⧸ v.strict

@[no_expose]
instance : CommRing v.AssociatedGraded := inferInstanceAs (CommRing (v.rees ⧸ v.strict))

private def gradedQuotient : v.rees →+* v.AssociatedGraded := Ideal.Quotient.mk v.strict

private theorem gradedQuotient_surj : Function.Surjective v.gradedQuotient := Ideal.Quotient.mk_surjective

private theorem gradedQuotient_zero (p : v.rees) :
    v.gradedQuotient p = 0 ↔ ∀ d, v (p.val.coeff d) < d := by
  exact Ideal.Quotient.eq_zero_iff_mem (I := v.strict)

/-! ## Initial forms -/

/-- Initial form at degree `d`, zero unless `v x = d`. -/
def initialForm (d : Γ) (x : A) : v.AssociatedGraded :=
  if h : v x ≤ d then v.gradedQuotient ⟨single d x, v.singleBound h⟩ else 0

private theorem initialForm_eq (hx : v x ≤ d) :
    v.initialForm d x = v.gradedQuotient ⟨single d x, v.singleBound hx⟩ := by
  rw [initialForm, dite_eq_left hx]

@[simp] theorem initialForm_eq_zero : v.initialForm d x = 0 ↔ v x ≠ d := by
  by_cases hx : v x ≤ d
  · rw [v.initialForm_eq hx, v.gradedQuotient_zero]
    change (∀ e, v ((single d x).coeff e) < e) ↔ _
    constructor
    · intro h
      exact (show v x < d by simpa using h d).ne
    · intro hn e
      rw [coeff_single, Finsupp.single_apply]
      by_cases h : d = e
      · subst e; simpa using lt_of_le_of_ne hx hn
      · simp [h]
  · rw [initialForm, dite_eq_right hx]
    exact iff_of_true rfl (fun h => hx h.le)

theorem initialForm_ne_zero : v.initialForm d x ≠ 0 ↔ v x = d := v.initialForm_eq_zero.not.trans not_not

theorem initialForm_eq_zero_of_lt (hx : v x < d) : v.initialForm d x = 0 := v.initialForm_eq_zero.mpr hx.ne

@[simp] theorem initialForm_zero (d : Γ) : v.initialForm d 0 = 0 := by simp

@[simp] theorem initialForm_one : v.initialForm 0 1 = 1 := by
  rw [v.initialForm_eq v.map_one.le]
  exact map_one v.gradedQuotient

theorem initialForm_add (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d (x + y) = v.initialForm d x + v.initialForm d y := by
  rw [v.initialForm_eq (v.map_add_le hx hy), v.initialForm_eq hx, v.initialForm_eq hy, ← map_add]
  exact congrArg _ (Subtype.ext (single_add ..))

private theorem mulBound (hx : v x ≤ d) (hy : v y ≤ e) : v (x * y) ≤ ↑(d + e) := by
  rw [v.map_mul, WithBot.coe_add]
  exact add_le_add hx hy

theorem initialForm_mul (hx : v x ≤ d) (hy : v y ≤ e) :
    v.initialForm (d + e) (x * y) = v.initialForm d x * v.initialForm e y := by
  rw [v.initialForm_eq (v.mulBound hx hy), v.initialForm_eq hx, v.initialForm_eq hy, ← map_mul]
  exact congrArg _ (Subtype.ext (single_mul_single ..).symm)

private theorem gradedQuotient_sum (p : v.rees) :
    v.gradedQuotient p = ∑ d ∈ p.val.coeff.support, v.initialForm d (p.val.coeff d) := by
  let f (d) : v.rees := ⟨single d (p.val.coeff d), v.singleBound (p.property d)⟩
  have h : (∑ d ∈ p.val.coeff.support, f d) = p := by
    ext : 1
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_coeff_single _
  refine (congrArg v.gradedQuotient h.symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => (v.initialForm_eq (p.property d)).symm

/-- Induction on elements of the associated graded. -/
@[elab_as_elim]
theorem graded_induction {motive : v.AssociatedGraded → Prop} (z : v.AssociatedGraded)
    (initialForm : ∀ (d : Γ) x, v x ≤ d → motive (v.initialForm d x))
    (add : ∀ z t, motive z → motive t → motive (z + t)) : motive z := by
  obtain ⟨p, rfl⟩ := v.gradedQuotient_surj z
  rw [v.gradedQuotient_sum]
  have hz : motive 0 := by simpa using initialForm 0 0 (by simp)
  exact Finset.sum_induction _ _ add hz fun d _ => initialForm _ _ (p.property d)

/-! ## Universal property -/

section
variable {M : Type*} [AddCommGroup M] (f : Γ → A → M)
  (hlt : ∀ ⦃d : Γ⦄ ⦃x⦄, v x < d → f d x = 0)
  (hadd : ∀ ⦃d : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ d → f d (x + y) = f d x + f d y)

private def onRees : v.rees →+ M where
  toFun p := p.val.coeff.sum f
  map_zero' := by simp
  map_add' p q := by
    change (p.val.coeff + q.val.coeff).sum f = _
    have hz (d) : f d 0 = 0 := hlt (by simp)
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun d _ => hz d)]
    rw [Finsupp.sum_of_support_subset p.val.coeff
      (Finset.subset_union_left (s₂ := q.val.coeff.support)) _ (fun d _ => hz d)]
    rw [Finsupp.sum_of_support_subset q.val.coeff
      (Finset.subset_union_right (s₁ := p.val.coeff.support)) _ (fun d _ => hz d)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => hadd (p.property d) (q.property d)

/-- Lift an additive map out of `v.AssociatedGraded` from its values on initial forms. -/
def gradedAddLift : v.AssociatedGraded →+ M :=
  v.gradedQuotient.toAddMonoidHom.liftOfSurjective v.gradedQuotient_surj
    ⟨v.onRees f hlt hadd, by
      intro p hp
      change p.val.coeff.sum f = 0
      exact Finset.sum_eq_zero fun d _ => hlt ((v.gradedQuotient_zero p).mp hp d)⟩

theorem gradedAddLift_initialForm (hx : v x ≤ d) :
    v.gradedAddLift f hlt hadd (v.initialForm d x) = f d x := by
  rw [v.initialForm_eq hx]
  have h (p) : v.gradedAddLift f hlt hadd (v.gradedQuotient p) = v.onRees f hlt hadd p := by
    unfold gradedAddLift
    exact AddMonoidHom.liftOfRightInverse_comp_apply ..
  rw [h]
  change (single d x).coeff.sum f = _
  rw [coeff_single, Finsupp.sum_single_index (hlt (by simp))]

end

section
variable {R : Type*} [CommRing R] (f : Γ → A → R)
  (hlt : ∀ ⦃d : Γ⦄ ⦃x⦄, v x < d → f d x = 0)
  (hadd : ∀ ⦃d : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ d → f d (x + y) = f d x + f d y)
  (hone : f 0 1 = 1)
  (hmul : ∀ ⦃d e : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ e → f (d + e) (x * y) = f d x * f e y)

/-- Lift a ring homomorphism out of `v.AssociatedGraded` from its values on initial forms. -/
def gradedLift : v.AssociatedGraded →+* R where
  toFun := v.gradedAddLift f hlt hadd
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [← v.initialForm_one, v.gradedAddLift_initialForm _ _ _ v.map_one.le, hone]
  map_mul' z t := by
    induction z using v.graded_induction with
    | initialForm d x hx =>
      induction t using v.graded_induction with
      | initialForm e y hy =>
        rw [v.gradedAddLift_initialForm _ _ _ hx, v.gradedAddLift_initialForm _ _ _ hy,
          ← v.initialForm_mul hx hy,
          v.gradedAddLift_initialForm _ _ _ (v.mulBound hx hy), hmul hx hy]
      | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
    | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]

theorem gradedLift_initialForm (hx : v x ≤ d) :
    v.gradedLift f hlt hadd hone hmul (v.initialForm d x) = f d x :=
  v.gradedAddLift_initialForm f hlt hadd hx

end

/-! ## Grading -/

private def coaction : v.AssociatedGraded →+* AddMonoidAlgebra v.AssociatedGraded Γ :=
  v.gradedLift (fun d x => single d (v.initialForm d x))
    (fun _ _ hx => by rw [v.initialForm_eq_zero_of_lt hx, single_zero])
    (fun _ _ _ hx hy => by rw [v.initialForm_add hx hy, single_add])
    (by rw [v.initialForm_one, one_def])
    (fun _ _ _ _ hx hy => by rw [v.initialForm_mul hx hy, single_mul_single])

private theorem coaction_initialForm (hx : v x ≤ d) :
    v.coaction (v.initialForm d x) = single d (v.initialForm d x) := by
  rw [coaction, gradedLift_initialForm _ _ _ _ _ _ hx]

/-- Grading on the associated graded ring. -/
def grading : Grading Γ v.AssociatedGraded where
  coaction := v.coaction
  homogeneous_induction P hom add z := by
    induction z using v.graded_induction with
    | initialForm d x hx => exact hom d _ (v.coaction_initialForm hx)
    | add _ _ i j => exact add _ _ i j

@[simp] theorem hasDegree_initialForm (d : Γ) (x : A) : v.grading.HasDegree d (v.initialForm d x) := by
  by_cases h : v x = d
  · exact ⟨v.coaction_initialForm h.le⟩
  · rw [v.initialForm_eq_zero.mpr h]
    exact v.grading.hasDegree_zero _

theorem exists_initialForm {z : v.AssociatedGraded} (hz : v.grading.HasDegree d z) :
    ∃ x, v x ≤ d ∧ v.initialForm d x = z := by
  rw [← hz.proj_eq]
  clear hz
  induction z using v.graded_induction with
  | initialForm e x hx =>
    obtain rfl | h := eq_or_ne e d
    · exact ⟨x, hx, (v.hasDegree_initialForm _ x).proj_eq.symm⟩
    · rw [(v.hasDegree_initialForm _ x).proj_eq_zero h]
      exact ⟨0, by simp, v.initialForm_zero _⟩
  | add _ _ ih jh =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, j⟩ := jh
    exact ⟨x + y, v.map_add_le hx hy, by rw [v.initialForm_add hx hy, h, j, map_add]⟩

/-! ## Calculations -/

@[simp] theorem initialForm_neg (d : Γ) (x : A) : v.initialForm d (-x) = -v.initialForm d x := by
  by_cases h : v x = d
  · rw [eq_neg_iff_add_eq_zero, ← v.initialForm_add (by simpa using h.le) h.le]
    simp
  · have h' : v (-x) ≠ d := by simpa using h
    rw [v.initialForm_eq_zero.mpr h', v.initialForm_eq_zero.mpr h, neg_zero]

theorem initialForm_sub (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d (x - y) = v.initialForm d x - v.initialForm d y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, v.initialForm_add hx (by simpa using hy), v.initialForm_neg]

theorem initialForm_eq_initialForm (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d x = v.initialForm d y ↔ v (x - y) < d := by
  rw [← sub_eq_zero, ← v.initialForm_sub hx hy, v.initialForm_eq_zero]
  exact ⟨lt_of_le_of_ne (v.map_sub_le hx hy), ne_of_lt⟩

theorem initialForm_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≤ d) :
    v.initialForm d (∑ i ∈ s, f i) = ∑ i ∈ s, v.initialForm d (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    have hs : ∀ j ∈ s, v (f j) ≤ d := fun j hj => h j (by simp [hj])
    rw [Finset.sum_cons, Finset.sum_cons, v.initialForm_add (h i (by simp)) (v.map_sum_le hs), ih hs]

theorem initialForm_sum_ne_zero {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≤ d) :
    ∑ i ∈ s, v.initialForm d (f i) ≠ 0 ↔ v (∑ i ∈ s, f i) = d := by
  rw [← v.initialForm_sum h, v.initialForm_ne_zero]

theorem initialForm_prod {ι : Type*} {s : Finset ι} {f : ι → A} {w : ι → Γ}
    (h : ∀ i ∈ s, v (f i) ≤ w i) :
    v.initialForm (∑ i ∈ s, w i) (∏ i ∈ s, f i) = ∏ i ∈ s, v.initialForm (w i) (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    have hs : ∀ j ∈ s, v (f j) ≤ w j := fun j hj => h j (by simp [hj])
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons, v.initialForm_mul (h i (by simp)) _, ih hs]
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_le_sum hs

theorem initialForm_pow (hx : v x ≤ d) (n : ℕ) :
    v.initialForm (n • d) (x ^ n) = v.initialForm d x ^ n := by
  simpa using v.initialForm_prod (s := Finset.range n) (f := fun _ => x) (w := fun _ => d)
    (fun _ _ => hx)

/-! ## Symbol -/

/-- The initial form at degree `v.value x`, zero if `v x = ⊥`. -/
def principalSymbol : A →*₀ v.AssociatedGraded where
  toFun x := v.initialForm (v.value x) x
  map_zero' := v.initialForm_zero _
  map_one' := by rw [v.value_one, v.initialForm_one]
  map_mul' x y := by
    rw [← v.initialForm_mul (v.le_value x) (v.le_value y)]
    by_cases h : v (x * y) = ⊥
    · exact (v.initialForm_eq_zero.mpr (by rw [h]; exact Ne.symm WithBot.coe_ne_bot)).trans
        (v.initialForm_eq_zero.mpr (by rw [h]; exact Ne.symm WithBot.coe_ne_bot)).symm
    · rw [v.map_mul, WithBot.add_eq_bot, not_or] at h
      rw [v.value_mul_of_ne_bot h.1 h.2]

@[simp] theorem initialForm_value (x : A) : v.initialForm (v.value x) x = v.principalSymbol x := by rfl

theorem initialForm_eq_principalSymbol (h : v x = d) : v.initialForm d x = v.principalSymbol x := by
  rw [← v.value_eq h, v.initialForm_value]

theorem initialForm_eq_if (d : Γ) (x : A) :
    v.initialForm d x = if v x = d then v.principalSymbol x else 0 := by
  split
  · exact v.initialForm_eq_principalSymbol ‹_›
  · exact v.initialForm_eq_zero.mpr ‹_›

@[simp] theorem principalSymbol_eq_zero : v.principalSymbol x = 0 ↔ v x = ⊥ := by
  rw [← v.initialForm_value, v.initialForm_eq_zero]
  constructor
  · intro h
    by_contra hn
    exact h (v.eq_value_of_ne_bot hn)
  · intro h he
    exact WithBot.coe_ne_bot (he.symm.trans h)

theorem principalSymbol_ne_zero [v.Faithful] (hx : x ≠ 0) : v.principalSymbol x ≠ 0 :=
  v.principalSymbol_eq_zero.not.mpr (v.ne_bot hx)

@[simp] theorem hasDegree_principalSymbol (x : A) :
    v.grading.HasDegree (v.value x) (v.principalSymbol x) := by
  rw [← v.initialForm_value]; exact v.hasDegree_initialForm _ _

@[simp] theorem isHomogeneous_principalSymbol (x : A) :
    v.grading.IsHomogeneous (v.principalSymbol x) :=
  (v.hasDegree_principalSymbol x).isHomogeneous

theorem exists_principalSymbol_of_ne_zero {z : v.AssociatedGraded}
    (hz : v.grading.HasDegree d z) (hne : z ≠ 0) :
    ∃ x, v x = d ∧ v.principalSymbol x = z := by
  obtain ⟨x, _, rfl⟩ := v.exists_initialForm hz
  have hx := v.initialForm_ne_zero.mp hne
  exact ⟨x, hx, (v.initialForm_eq_principalSymbol hx).symm⟩

theorem exists_principalSymbol {z : v.AssociatedGraded} (hz : v.grading.IsHomogeneous z) :
    ∃ x, v.principalSymbol x = z := by
  by_cases h : z = 0
  · exact ⟨0, by rw [map_zero, h]⟩
  obtain ⟨_, hd⟩ := hz
  obtain ⟨x, _, hx⟩ := v.exists_principalSymbol_of_ne_zero hd h
  exact ⟨x, hx⟩

/-- Symbol induction. -/
@[elab_as_elim]
theorem principalSymbol_induction {motive : v.AssociatedGraded → Prop} (z : v.AssociatedGraded)
    (principalSymbol : ∀ x, motive (v.principalSymbol x))
    (add : ∀ z t, motive z → motive t → motive (z + t)) : motive z := by
  refine v.grading.induction z ?_ add
  intro _ x hx
  obtain ⟨x, rfl⟩ := v.exists_principalSymbol hx.isHomogeneous
  exact principalSymbol x

instance : IsDomain v.AssociatedGraded := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · refine v.grading.noZeroDivisors ?_
    intro z t hz ht
    obtain ⟨x, rfl⟩ := v.exists_principalSymbol hz
    obtain ⟨y, rfl⟩ := v.exists_principalSymbol ht
    rw [← map_mul]
    simp only [Ne, v.principalSymbol_eq_zero, v.map_mul, WithBot.add_eq_bot, not_or]
    exact fun hx hy => ⟨hx, hy⟩
  · exact ⟨1, 0, by rw [← v.initialForm_one]; exact v.initialForm_ne_zero.mpr v.map_one⟩

@[simp] theorem principalSymbol_neg (x : A) : v.principalSymbol (-x) = -v.principalSymbol x := by
  rw [← v.initialForm_value, v.value_neg, v.initialForm_neg, v.initialForm_value]

theorem val_eq_of_principalSymbol_eq (h : v.principalSymbol x = v.principalSymbol y) : v x = v y := by
  by_cases hx : v.principalSymbol x = 0
  · rw [v.principalSymbol_eq_zero.mp hx, v.principalSymbol_eq_zero.mp (h.symm.trans hx)]
  · have hy : v.principalSymbol y ≠ 0 := h ▸ hx
    have he := (v.hasDegree_principalSymbol x).unique (h.symm ▸ v.hasDegree_principalSymbol y) hx
    rw [v.eq_value_of_ne_bot (v.principalSymbol_eq_zero.not.mp hx),
      v.eq_value_of_ne_bot (v.principalSymbol_eq_zero.not.mp hy), he]

theorem principalSymbol_eq_of_sub_lt (h : v (x - y) < v x) : v.principalSymbol x = v.principalSymbol y := by
  have h' : v y = v x := v.map_eq_of_sub_lt (by rwa [v.map_sub_swap])
  have hx := v.eq_value_of_ne_bot (bot_lt_of_lt h).ne'
  have hy := h'.trans hx
  rw [← v.initialForm_eq_principalSymbol hx, ← v.initialForm_eq_principalSymbol hy,
    v.initialForm_eq_initialForm hx.le hy.le]
  exact h.trans_eq hx

theorem principalSymbol_eq_principalSymbol (hx : v x ≠ ⊥) :
    v.principalSymbol x = v.principalSymbol y ↔ v (x - y) < v x := by
  refine ⟨fun h => ?_, v.principalSymbol_eq_of_sub_lt⟩
  have hx := v.eq_value_of_ne_bot hx
  have hy := (v.val_eq_of_principalSymbol_eq h).symm.trans hx
  rw [← v.initialForm_eq_principalSymbol hx, ← v.initialForm_eq_principalSymbol hy,
    v.initialForm_eq_initialForm hx.le hy.le] at h
  exact h.trans_eq hx.symm

section
variable {K : Type*} [Field K] (w : LogValuation K Γ)

/-- Nonzero homogeneous elements are units for a valued field. -/
theorem isUnit_of_isHomogeneous {z : w.AssociatedGraded} (hz : w.grading.IsHomogeneous z)
    (hne : z ≠ 0) : IsUnit z := by
  obtain ⟨x, rfl⟩ := w.exists_principalSymbol hz
  have hx : x ≠ 0 := by simpa using hne
  exact (isUnit_iff_ne_zero.mpr hx).map w.principalSymbol

end

/-! ## Characteristic -/

theorem initialForm_natCast (n : ℕ) : v.initialForm 0 (n : A) = n := by
  suffices v (n : A) ≤ 0 ∧ v.initialForm 0 (n : A) = n from this.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact ⟨v.map_add_le ih.1 v.map_one.le,
      by rw [v.initialForm_add ih.1 v.map_one.le, ih.2, v.initialForm_one]⟩

instance (p : ℕ) [CharP A p] [Fact p.Prime] : CharP v.AssociatedGraded p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← v.initialForm_natCast, CharP.cast_eq_zero, v.initialForm_zero]

/-! ## Base field algebra -/

/-- A wrapper to keep the algebra map opaque under instance reduction. -/
def gradedCast (x : A) : v.AssociatedGraded := v.initialForm 0 x

theorem gradedCast_eq (x : A) : v.gradedCast x = v.initialForm 0 x := by rfl

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k]

instance (priority := 800) : Algebra k v.AssociatedGraded :=
  RingHom.toAlgebra
    { toFun := fun c => v.gradedCast (algebraMap _ _ c)
      map_one' := by rw [map_one, gradedCast_eq, v.initialForm_one]
      map_zero' := by rw [map_zero, gradedCast_eq, v.initialForm_zero]
      map_add' := fun c c' => by
        simp only [gradedCast_eq, map_add]
        exact v.initialForm_add (v.trivial_le _) (v.trivial_le _)
      map_mul' := fun c c' => by
        simp only [gradedCast_eq, map_mul]
        rw [← v.initialForm_mul (v.trivial_le c) (v.trivial_le c'), add_zero] }

@[simp] theorem initialForm_algebraMap (c : k) :
    v.initialForm 0 (algebraMap k A c) = algebraMap k v.AssociatedGraded c := by rfl

@[simp] theorem principalSymbol_algebraMap (c : k) :
    v.principalSymbol (algebraMap k A c) = algebraMap k v.AssociatedGraded c := by
  rw [← v.initialForm_value, v.value_algebraMap, v.initialForm_algebraMap]

theorem principalSymbol_smul (c : k) (x : A) : v.principalSymbol (c • x) = c • v.principalSymbol x := by
  rw [Algebra.smul_def, map_mul, principalSymbol_algebraMap, Algebra.smul_def]

theorem initialForm_smul (d : Γ) (c : k) (x : A) : v.initialForm d (c • x) = c • v.initialForm d x := by
  by_cases h : c = 0
  · simp [h]
  rw [v.initialForm_eq_if, v.initialForm_eq_if, v.map_smul h]
  split
  · exact v.principalSymbol_smul c x
  · rw [smul_zero]

instance : v.grading.DegreeZeroScalars k where
  hasDegree c := by rw [← v.initialForm_algebraMap]; exact v.hasDegree_initialForm ..

end OAI.RingTheory.LogValuation
