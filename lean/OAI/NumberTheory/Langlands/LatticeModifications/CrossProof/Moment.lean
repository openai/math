module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
public import OAI.NumberTheory.Langlands.AG.Integrate
public import OAI.NumberTheory.Langlands.AG.Strong

/-!
# Mixed moments of two projective towers

For the pair-of-wings calculation.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open AG Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
  {X P B : C} {f : X ⟶ B}

lemma forget {i : X ⟶ P} {p : P ⟶ B} (hp : BProper p) (pi' : BProper i)
    (z : Op p) (u : Op i) (e : i ≫ p = f) :
    (z.thenAs u e).post i e = capOut (u.post i (Category.comp_id _)) _ z :=
  (thenAs_post z u hp.rep pi' (.id _) _ (Category.id_comp _) e e).symm

@[simp] lemma integral_zero (x : A X) : integral (f := f) 0 x = 0 :=
  map_zero ((postₗ f (Category.comp_id _)).comp (capOut x _))

lemma integral_add (z w : Op f) (x : A X) :
    integral (z+w) x = integral z x + integral w x :=
  map_add ((postₗ f (Category.comp_id _)).comp (capOut x _)) z w

lemma integral_cap (hf : BRep f) (z : Op f) (x y : A X) :
    integral (capOut x _ z) y = integral z (x * y) := by
  rw [integral_def, integral_def, mul_comm, A.mul_def,
    ← assoc _ _ _ hf (.id _) (.id _) (Category.id_comp _) (Category.id_comp _)]
  rfl

lemma detect {a : Op f} {x : A X} {r} (h : a.ProjLaw x r) (z : Op f)
    (hz : ∀ i < r, integral z (x^i) = 0) : z = 0 := by
  refine (h.ops (.id _) (Category.comp_id _)).detect ?_
  intro i hi
  change integral z _ = integral 0 _
  rw [hz i hi, integral_zero]

lemma integral_pb {a : Op f} {x : A X} {r} (h : a.ProjLaw x r) {i} (hi : i < r) :
    integral a (x^i) = if i+1=r then 1 else 0 := by
  apply A.ext
  intro T _ u w
  obtain ⟨U, v, q, s⟩ := obtain_pb f u
  have := h.proper.rep s
  have e := (h.basis s).pair (i := i) (j := 0) (by omega) w
  change projGet x s i (A.cap v (x^0) (a.act s w)) = _ at e
  rw [pow_zero, map_one, Module.End.one_apply, Nat.add_zero] at e
  rw [cap_integral _ h.proper s]
  change projGet x s i _ = _
  rw [e]
  split <;> simp

/-- One of two towers mapping to the pair. Order outer (closest to base), inner. -/
structure Tower {P B : C} (p : P ⟶ B) (x y : A P) (d h : ℕ) where
  Y : C
  X : C
  π : Y ⟶ B
  σ : X ⟶ Y
  j : X ⟶ P
  q : X ⟶ B
  toStage : σ ≫ π = q
  toPair : j ≫ p = q
  proper : BProper j
  α : Op π
  β : Op σ
  t : A Y
  pull : A.pull j x = A.pull σ t
  outer : α.ProjLaw t d
  inner : β.ProjLaw (A.pull j y) (h+1)

namespace Tower

variable {p : P ⟶ B} {x y : A P} {d h : ℕ} (hp : BProper p) (e : Tower p x y d h)

lemma qprop : BProper e.q :=
  e.toStage ▸ e.inner.proper.comp e.outer.proper

def emit : Op p :=
  (e.α.thenAs e.β e.toStage).post e.j e.toPair

include hp

lemma skinny (i j : ℕ) (hj : j ≤ h) :
    integral e.emit (x^i*y^j) = if j=h then integral e.α (e.t^i) else 0 := by
  rw [emit, integral_post _ hp e.proper, integral_thenAs _ _ e.outer.proper e.inner.proper,
    map_mul, map_pow, e.pull, map_pow, ← map_pow, integral_pull_mul _ e.inner.proper,
    integral_pb e.inner (by omega)]
  by_cases hj' : j=h <;> simp [hj']

lemma emit_ne [Nontrivial (A B)] (hd : 0 < d) : e.emit ≠ 0 := by
  intro eq
  have ht := skinny hp e (d-1) h le_rfl
  rw [eq, integral_zero, ite_eq_left rfl, integral_pb e.outer (by omega), ite_eq_left (by omega)] at ht
  exact zero_ne_one ht

lemma inner_moment (z : Op e.q) (i j : ℕ) :
    integral (z.post e.j e.toPair) (x^i*y^j) =
      integral ((Op.bundleGet (A.pull e.j y) e.toStage j) z) (e.t^i) := by
  rw [integral_post _ hp e.proper, map_mul, map_pow, e.pull, ← map_pow, map_pow]
  change _ = integral ((capOut _ _ z).post _ _) _
  rw [integral_post _ e.outer.proper e.inner.proper, integral_cap e.qprop.rep, mul_comm, map_pow,
    map_pow]

lemma inner_zero (z : Op e.q) (j : ℕ)
    (h : ∀ i < d, integral (z.post e.j e.toPair) (x^i*y^j) = 0) :
    (Op.bundleGet (A.pull e.j y) e.toStage j) z = 0 :=
  detect e.outer _ (fun i hi => by rw [← inner_moment hp e z, h i hi])

variable (r : Tower p y x h d)

/-- Mixed probing just the thin range through one boundary. -/
lemma diag_moment (i j : ℕ) (hi : i < d) (hj : j ≤ h) :
    integral (e.emit + r.emit) (x^i*y^j) = if i+j+1=d+h then 1 else 0 := by
  rw [integral_add, skinny hp e i j hj, mul_comm, skinny hp r j i hi.le, ite_eq_right hi.ne,
    add_zero, integral_pb e.outer hi]
  split_ifs <;> first | rfl | omega

/-- If the defect of sliding x↔y lifts to both wings, the lift vanishes. -/
lemma ann (z : Op e.q) (w : Op r.q)
    (eq : z.post _ e.toPair = capOut (x-y) _ (e.emit + r.emit))
    (lift : w.post _ r.toPair = z.post _ e.toPair) :
    z = 0 := by
  apply (e.inner.ops e.outer.proper.rep e.toStage).detect
  intro j _
  rw [map_zero]
  refine inner_zero hp e z j fun i hi => ?_
  -- Move to the other wing so that j beyond the thin range is also covered.
  rw [← lift, mul_comm, inner_moment hp r, inner_zero hp r, integral_zero]
  intro k hk
  rw [lift, eq, integral_cap hp.rep, sub_mul, map_sub,
    mul_left_comm x, ← pow_succ', add_comm e.emit,
    diag_moment hp r e k (i+1) hk hi,
    ← mul_assoc, ← pow_succ', mul_comm _ (x^i), add_comm r.emit,
    diag_moment hp e r i (k+1) hi hk]
  rw [add_comm h d, show k + (i+1) = i + (k+1) by omega, sub_self]

omit hp in
private lemma slide (hp : BProper p) (z : Op p) (flat : capOut (x-y) _ z = 0) (i j : ℕ) :
    integral z (x^i*y^j) = integral z (x^(i+j)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have t : integral z ((x-y)*(x^i*y^j)) = 0 := by rw [← integral_cap hp.rep, flat, integral_zero]
    rw [sub_mul, map_sub, ← mul_assoc, ← pow_succ', mul_left_comm y, ← pow_succ',
      ih, show i + 1 + j = i + (j+1) by omega] at t
    exact (sub_eq_zero.mp t).symm

lemma unit_moment (flat : capOut (x-y) _ (e.emit + r.emit) = 0)
    (k : ℕ) (hk : k < d+h) :
    integral (e.emit + r.emit) (x^k) = if k+1=d+h then 1 else 0 := by
  by_cases hd : d=0
  · have u := diag_moment hp r e k 0 (by omega) (by omega)
    rw [add_comm r.emit, mul_comm, slide hp _ flat, zero_add, add_zero, add_comm h d] at u
    exact u
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < d ∧ j ≤ h ∧ k=i+j :=
    ⟨k-h, min k h, by omega, by omega, by omega⟩
  rw [← slide hp _ flat, diag_moment hp _ _ _ _ hi hj]

lemma norm (flat : capOut (x-y) _ (e.emit + r.emit) = 0)
    {a : Op f} {s : A X} (pb : a.ProjLaw s (d+h))
    {t : P ⟶ X} (pt : BProper t) (tf : t ≫ f = p) (pull : A.pull t s = x) :
    (e.emit + r.emit).post t tf = a := by
  apply (pb.ops (.id _) (Category.comp_id _)).detect
  intro i hi
  change integral _ _ = integral _ _
  rw [integral_post _ pb.proper pt, map_pow, pull, unit_moment hp _ _ flat i hi, integral_pb pb hi]

lemma vanish (u : Op e.j) (v : Op r.j)
    (eu : u.post _ (Category.comp_id _) = x - y) (ev : v.post _ (Category.comp_id _) = y - x) :
    (e.emit + r.emit).thenAs u e.toPair = 0 := by
  refine ann hp e r _ ((e.emit+r.emit).thenAs (-v) r.toPair) ?_ ?_
  · rw [forget hp e.proper, eu]
  · rw [forget hp r.proper, forget hp e.proper, eu,
      ← postₗ_apply, map_neg, postₗ_apply, ev, neg_sub]

/-- Normalization and supported vanishing after dividing by the ambient orientation. -/
theorem turn {a : Op f} {s : A X} (pb : a.ProjLaw s (d+h))
    {t : P ⟶ X} (pt : BProper t) (ep : t ≫ f = p) (pull : A.pull t s = x)
    {k : ℤ} (sa : a.Strong k)
    {μ : Op t} (combine : a.thenAs μ ep = e.emit + r.emit)
    (u : Op e.j) (v : Op r.j)
    (eu : u.post _ (Category.comp_id _) = x - y) (ev : v.post _ (Category.comp_id _) = y - x) :
    μ.thenAs u rfl = 0 ∧ capOut (x-y) _ μ = 0 ∧ μ.post _ (Category.comp_id _) = 1 := by
  have v0 := vanish hp e r u v eu ev
  have v1 : μ.thenAs u rfl = 0 := by
    apply sa.injective (e.proper.rep.comp pt.rep)
      (show (e.j ≫ t) ≫ f = e.q by rw [Category.assoc, ep, e.toPair])
    dsimp only
    rw [← assoc a _ _ pb.proper.rep pt.rep e.proper.rep ep e.toPair, combine, v0,
      ← thenAsₗ_apply, map_zero]
  refine ⟨v1, ?_, ?_⟩
  · rw [← eu, ← forget pt e.proper μ u rfl, v1, ← postₗ_apply, map_zero]
  · have vf : capOut (x-y) _ (e.emit + r.emit) = 0 := by
      rw [← eu, ← forget hp e.proper _ _ e.toPair, v0, ← postₗ_apply, map_zero]
    apply sa.injective (.id _) (Category.id_comp _)
    dsimp only
    rw [A.one_def, thenAs_unit a pb.proper.rep,
      thenAs_post a μ pb.proper.rep pt (.id _) _ _ ep ep, combine,
      norm hp e r vf pb pt ep pull]

end Tower
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
