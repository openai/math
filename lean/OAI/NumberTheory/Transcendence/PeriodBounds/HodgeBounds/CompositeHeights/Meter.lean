module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ScalarCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Shape
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The price of a gate

Given the endpoint prices from Nib,
charge linear token count for the modes
and amortize all other costs.
Via Puiseux Quote and FiniteCostEstimates APIs.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds Arith Filter
open scoped Kronecker PowerSeries

@[expose] public noncomputable section

namespace Airy

variable {K : Type} [Field K]

instance : Preorder (Airy K) := Preorder.lift val

lemma inj : Function.Injective (val (K := K)) := by rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : AddCommMonoid (Airy K) where
  add_assoc _ _ _ := inj (funext fun _ => add_assoc ..)
  zero_add _ := inj (funext fun _ => zero_add _)
  add_zero _ := inj (funext fun _ => add_zero _)
  add_comm _ _ := inj (funext fun _ => add_comm ..)
  nsmul n f := f.scale n (Nat.cast_nonneg n)
  nsmul_zero f := inj (funext fun v => by change ((0 : ℕ) : ℝ) * f v = 0; simp)
  nsmul_succ n f := inj (funext fun v => by
    change ↑(n + 1) * f v = ↑n * f v + f v
    simp [add_mul])

instance : IsOrderedAddMonoid (Airy K) where
  add_le_add_left _ _ h _ v := add_le_add_left (h v) _

end Airy

abbrev Fare := ℕ × Airy qbar

def Ink.tick (w : Ink) (n : ℕ) : Fare := (n, n • w.s)

lemma totalCharge_nonneg (f : Fare) : 0 ≤ f := ⟨Nat.zero_le _, f.2.nonneg⟩

/-- A matrix with a price tag. -/
def Tag (w : Ink) (e : ℕ+) (f : Fare)
    {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y (Puiseux Bool qbar)) : Prop :=
  ∀ v : Emb qbar, Quote (mesh e) v.base v.cHom (w.h v) (pin e f.1) (f.2 v) A

end

noncomputable section

local instance : IsDirectedOrder Fare := by
  exact ⟨fun a b => ⟨a+b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

private lemma tick_add (w : Ink) (a b : ℕ) :
    w.tick (a+b) = w.tick a + w.tick b := Prod.ext rfl (add_nsmul ..)

private lemma tick_mono (w : Ink) : Monotone w.tick :=
  fun _ _ h => ⟨h, fun _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (w.s.nonneg _)⟩

variable {w : Ink} {e : ℕ+} {f g : Fare}
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

private lemma Tag.mono {A : Matrix X Y (Puiseux Bool qbar)}
    (ha : Tag w e f A) (h : f ≤ g) :
    Tag w e g A :=
  fun v => (ha v).mono le_rfl (w.nn _) (pin_mono _ h.1) (h.2 v)

private lemma upcharge (n : ℕ) {A : Matrix X Y (Puiseux Bool qbar)}
    (h : ∀ v : Emb qbar,
      Quote (mesh e) v.base v.cHom (w.h v) (pin e f.1)
        (f.2 v + infinity v.base * n) A) :
    Tag w e (f + w.tick n) A := by
  intro v
  refine (h v).mono le_rfl (w.nn _) (pin_mono _ (Nat.le_add_right ..)) ?_
  change _ ≤ _ + n * w.s v
  rw [mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.lamp _) (Nat.cast_nonneg _))

private lemma Tag.add {A B : Matrix X Y (Puiseux Bool qbar)}
    (ha : Tag w e f A) (hb : Tag w e f B) :
    Tag w e (f + w.tick 1) (A + B) := by
  refine upcharge 1 (fun v => ?_)
  rw [Nat.cast_one, mul_one]
  exact (ha v).add_same (hb v)

private lemma Tag.mul {A : Matrix X Y (Puiseux Bool qbar)} {B : Matrix Y Z (Puiseux Bool qbar)}
    (ha : Tag w e f A) (hb : Tag w e g B) :
    Tag w e (f+g) (A * B) := by
  intro v
  rw [Prod.fst_add, pin_add]
  exact (ha v).mul (hb v)

/-- Scalar. -/
private abbrev Stamp (w : Ink) (e : ℕ+) (f : Fare) (x : Puiseux Bool qbar) :=
  Tag w e f (box x)

private lemma stamp_mul {a b} (ha : Stamp w e f a) (hb : Stamp w e g b) :
    Stamp w e (f+g) (a*b) := by
  intro v
  rw [Prod.fst_add, pin_add]
  exact Bill.mul (ha v) (hb v)

private lemma stamp_one : Stamp w e f 1 := by
  refine Tag.mono ?_ (totalCharge_nonneg _)
  intro v
  rw [Prod.fst_zero, pin_zero]
  exact bill_one

private lemma stamp_pow {a} {n} (ha : Stamp w e (w.tick n) a) (k : ℕ) :
    Stamp w e (w.tick (n*k)) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact stamp_one
  | succ k ih => rw [pow_succ, Nat.mul_succ, tick_add]; exact stamp_mul ih ha

/-! ## Frame series -/

variable {A G : Type} [CommRing A] [Group G]
  {m : Option (Sheet A)} {C : PuncturedLineData A} {c : A} {b : A →+* qbar}
  {F : Torsor C.B G} {u : Polynomial qbar}

private lemma ticket_cut {r : Reed m C c b F u e} (hr : Runs w r) (l : List (qbar × F)) :
    ∀ᶠ f : Fare in atTop, ∀ a, Stamp w e (w.tick 2) a → ∀ k,
      Stamp w e (f + w.tick (3*k))
        (PowerSeries.coeff k (Jet.cut C F HahnSeries.C r.π a l)) := by
  induction l with
  | nil =>
    exact .of_forall fun _ _ _ k _ => by
      simp only [Jet.cut, Jet.price, List.map_nil, List.sum_nil, map_zero]
      exact bill_zero
  | cons p l ih =>
    obtain ⟨f, hf⟩ := ih.exists
    obtain ⟨t, ht, hr⟩ := hr
    rw [ht.eq_slide] at hr
    obtain ⟨n, o, h⟩ := hr p.2
    let g : Fare := (0, ⟨fun v => fee v p.1, fun v => fee_nonneg .., (budget_fee _).light⟩)
    obtain ⟨u', hfu, hgu⟩ := directed_of (· ≤ ·) f (g + (n, o))
    filter_upwards [eventually_ge_atTop (u' + w.tick 1)] with f' hf' a ha k
    rw [Jet.cut, Jet.price, List.map_cons, List.sum_cons, map_add, RingHom.comp_apply,
      PowerSeries.coeff_C_mul]
    refine (Tag.add ?_ ((hf a ha k).mono (add_le_add hfu le_rfl))).mono ?_
    · rw [Jet.slide_rescale, RingHom.comp_apply, PowerSeries.coeff_rescale]
      have hg : Stamp w e g (HahnSeries.C p.1) := by
        intro v
        rw [show g.1 = 0 from rfl, pin_zero]
        apply bill_C
        rw [Emb.norm_cHom]
        exact fee_ok ..
      have hx : Stamp w e ((n, o) + w.tick k)
          (PowerSeries.coeff k (Jet.slide C F r.π 1 p.2)) := by
        intro v
        specialize h v k
        rw [add_comm k, mul_comm] at h
        exact h
      refine (stamp_mul hg (stamp_mul (stamp_pow ha k) hx)).mono ?_
      rw [add_left_comm (w.tick _), ← add_assoc, ← tick_add,
        show 2*k+k = 3*k by omega]
      exact add_le_add hgu le_rfl
    · rw [add_right_comm]
      exact add_le_add hf' le_rfl

variable [Fintype G]

/-- Both shapes of frame. A constant offset absorbs all kit and group
costs; doesn't depend on number of columns used to evaluate ρ. -/
private lemma panel (r : Reed m C c b F u e) (hr : Runs w r)
    {I J : Type} [Fintype I] [Fintype J] (p : I → J → G → List (qbar × F)) :
    ∀ᶠ f : Fare in atTop,
      ∀ {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]
        (a), Stamp w e (w.tick 2) a →
        ∀ (ρ : G → Equiv.Perm U) (x : I × U ≃ X) (y : J × U ≃ Y)
          (M : Matrix X Y (PowerSeries (Puiseux Bool qbar))),
          (∀ i j k l, M (x (i,k)) (y (j,l)) =
            ∑ g, if ρ g l = k then Jet.cut C F HahnSeries.C r.π a (p i j g) else 0) →
          ∀ d, Tag w e (f + w.tick (5*d)) (jetMat d M) := by
  obtain ⟨f, h⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun g => ticket_cut hr (p i j g)).exists
  let l := Fintype.card G
  let n := Fintype.card I + Fintype.card J
  filter_upwards [eventually_ge_atTop (f + w.tick (l + n))]
    with f' hf X Y U _ _ _ _ a ha ρ x y M hM d
  have hcost : (f + w.tick (3*d)) + w.tick (l+n+2*d) ≤ f' + w.tick (5*d) := by
    rw [add_assoc, ← tick_add, show 3*d+(l+n+2*d) = (l+n)+5*d by omega, tick_add, ← add_assoc]
    exact add_le_add hf le_rfl
  refine Tag.mono (upcharge _ (fun v => ?_)) hcost
  rw [Nat.cast_add, mul_add, Nat.cast_mul, Nat.cast_ofNat, ← add_assoc]
  apply quote_jetMat
  intro t ht
  let K := M.map (PowerSeries.coeff t)
  change Quote _ _ _ _ _ _ K
  rw [Nat.cast_add, mul_add, ← add_assoc,
    show (n : ℝ) = (Fintype.card I : ℝ) + Fintype.card J from Nat.cast_add ..]
  suffices qq : Quote (mesh e) v.base v.cHom (w.h v) (pin e (f+w.tick (3*d)).1)
      ((f+w.tick (3*d)).2 v + infinity v.base * l +
        infinity v.base * ((Fintype.card I : ℝ) + Fintype.card J))
        (K.reindex x.symm y.symm) by
    simpa using qq.reindex x y
  refine quote_block (fun i j => ?_)
  have hq (g : G) := (h i j g a ha t).mono (add_le_add le_rfl
    (tick_mono _ (Nat.mul_le_mul_left _ ht.le))) v
  let c g := PowerSeries.coeff t (Jet.cut C F HahnSeries.C r.π a (p i j g))
  have he : (K.reindex x.symm y.symm).submatrix (Prod.mk i) (Prod.mk j) =
      Jet.beat ρ c := by
    ext k l : 1
    simp [Jet.beat_apply, K, hM, apply_ite (PowerSeries.coeff t), c]
  rw [he, Jet.beat]
  refine quote_total fun g => ?_
  simpa only [add_zero] using Bill.smul (hq g) (quote_pmat (ρ g))

/-! ## The elementary step -/

omit [Fintype G] in
private lemma stamp_spot {c' u'} {r : Reed m C c b F u e} {q : Reed m C c' b F u' e}
    (hr : Spot w r) (hq : Spot w q) :
    Stamp w e (w.tick 2) (q.π (Jet.coord C F) - r.π (Jet.coord C F)) := by
  intro v
  rw [sub_eq_add_neg]
  refine ((hq v).add_same (hr v).neg).mono le_rfl (w.nn _) (pin_nonneg _ _) ?_
  change _ ≤ ((2 : ℕ) : ℝ) * w.s v
  push_cast
  linarith only [w.lamp v]

private lemma tag_translate (U : Type) [Fintype U] [DecidableEq U] (d l)
    {δ} (h : Stamp w e (w.tick 2) δ) :
    Tag w e (w.tick (d+4*l))
      ((1 : Matrix U U (Puiseux Bool qbar)) ⊗ₖ translateMat d l δ) := by
  rw [show d+4*l = 2*l + (d+l*2) by omega, tick_add]
  refine upcharge _ (fun v => ?_)
  have k := quote_translateMat d fun k (hk : k < l) =>
    ((stamp_pow h k).mono (tick_mono _ (Nat.mul_le_mul_left _ hk.le))) v
  simpa only [zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    using (quote_one (X := U)).kron k

private lemma tag_step {c' u'} {p : Reed m C c b F u e} {q : Reed m C c' b F u' e}
    (hp : Spot w p ∧ Runs w p) (hq : Spot w q ∧ Runs w q) (k : Jet.Kit C F) :
    ∀ᶠ f : Fare in atTop, ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : G → Equiv.Perm X)
        (norm : Bool) (D d l : ℕ), d+l ≤ D →
      Tag w e (f + w.tick (10*D)) (Jet.step C F k HahnSeries.C ρ p.π q.π norm d l) := by
  obtain ⟨f, A⟩ := (panel p hp.2 fun i (_ : Unit) => k.F' i).exists
  obtain ⟨g, B⟩ := (panel q hq.2 fun (_ : Unit) j => k.F j).exists
  filter_upwards [eventually_ge_atTop (f+g)] with h hh X _ _ ρ norm D d l hD
  let z := q.π (Jet.coord C F) - p.π (Jet.coord C F)
  have hz := stamp_spot hp.1 hq.1
  have ha : Stamp w e (w.tick 2) (if norm then z else 1) := by split; exact hz; exact stamp_one
  have hb : Stamp w e (w.tick 2) (if norm then 1 else z) := by split; exact stamp_one; exact hz
  have hb' : Stamp w e (w.tick 2) (-(if norm then 1 else z)) := fun v => (hb v).neg
  unfold Jet.step Lift.gate
  refine Tag.mono (Tag.mul (tag_translate _ _ _ hb') (Tag.mul
    (B _ ha ρ (Equiv.punitProd _) (.refl _) _ (by intros; rfl) l)
    ((tag_translate _ _ _ hb).mul
      (A _ ha ρ (.refl _) (Equiv.punitProd _) _ (by intros; rfl) d)))) ?_
  calc
    _ = f+g + w.tick ((d+4*l)+(5*l)+(l+4*d)+5*d) := by
      simp only [tick_add]; ac_rfl
    _ ≤ _ := add_le_add hh (tick_mono _ (by omega))

variable {I : Type} {B : I → Build A} {a : Rig B}
  {V : I → Finset A} [Algebra ℚ A] [Algebra.Smooth ℚ A]

private lemma tag_steps (h : Lit w a m V) :
    ∃ f, ∀ {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] (g : Matrix X X (Puiseux Bool qbar)),
      a.Steps m V D g → Tag w a.e (f + w.tick (10*D)) g := by
  have := Rig.finite_inside V
  have ht j x : Finite (a.Tip m j x) := Reed.finite_reed
  obtain ⟨f, hf⟩ := (eventually_all.mpr fun j =>
    eventually_all.mpr fun x : {x // inside V (a.i j) x} =>
      eventually_all.mpr fun y : {y // inside V (a.i j) y} =>
        eventually_all.mpr fun p =>
          eventually_all.mpr fun q => tag_step (h j x.2 p) (h j y.2 q) (a.W j).kit).exists
  refine ⟨f, fun g H => ?_⟩
  cases H with
  | step j ρ norm width hx hy p q =>
    exact hf j ⟨_, hx⟩ ⟨_, hy⟩ p q ρ norm _ _ _ width

/-! ## Charging the knot -/

private lemma tag_knot {P : Leaves (Puiseux Bool qbar)} {n : ℕ}
    (h : ∀ {X : Type} [Fintype X] [DecidableEq X] (g : Matrix X X (Puiseux Bool qbar)),
      P g → Tag w e f g)
    [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)}
    (hg : Knot P n g) :
    Tag w e ((2^n : ℕ) • (f + w.tick 1)) g := by
  let a := f + w.tick 1
  have l : f ≤ a := le_add_of_nonneg_right (totalCharge_nonneg _)
  intro v
  have t : infinity v.base ≤ a.2 v := by
    calc
      _ ≤ w.s v := w.lamp v
      _ ≤ (w.tick 1).2 v := by change _ ≤ (1 • w.s) v; rw [one_smul]
      _ ≤ _ := le_add_of_nonneg_left (f.2.nonneg _)
  change Quote _ _ _ _ (pin e ((2^n : ℕ) * a.1)) (↑(2^n : ℕ) * a.2 v) _
  rw [pin_eq_smul, mul_smul, ← pin_eq_smul, ← nsmul_eq_mul]
  exact hg.price (pin_nonneg _ _) t (w.nn _) (fun g hg => (h g hg).mono l v)

/-- A price tag for every gate on a lit stage. -/
public lemma meter (h : Lit w a m V) (n : ℕ) :
    ∃ f, ∀ {D : ℕ} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)},
      Knot (a.Steps m V D) n g → Tag w a.e (f + w.tick (2^n * 10 * D)) g := by
  obtain ⟨f, hf⟩ := tag_steps h
  refine ⟨(2^n : ℕ) • (f + w.tick 1), ?_⟩
  intro D X _ _ g hg
  have t : w.tick (2^n * 10 * D) = (2^n : ℕ) • w.tick (10*D) := by
    rw [mul_assoc]
    exact Prod.ext (by simp [Ink.tick]) (mul_smul _ _ w.s)
  rw [t, ← smul_add, add_right_comm]
  exact tag_knot (fun g => hf g) hg

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
