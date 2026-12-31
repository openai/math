module

public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
public import OAI.NumberTheory.Langlands.LMS.Height.Jets
import OAI.NumberTheory.Langlands.LMS.Height.Support

/-!
# Adjusting references

Real-valued algebra for the finite adjustment charge. Height law proofs
given solar pairing theory and the implication from supermodularity and
shift-covariance to concavity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Height

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {G : LMS C} {L : I → LMS C}
  (n : I → ℝ) (R : ∀ i, G.Solar (L i))
  {A B : Row C}
  (s : Finset I)

def charge (z : ∀ i, L i A) (x : G A) : ℝ := ∑ i ∈ s, n i * (R i).J x (z i)

def level (z : ∀ i, L i A) : ℝ := ∑ i ∈ s, n i * rk (z i)

theorem level_mul (z : ∀ i, L i A) (w : ∀ i, L i B) :
    level n s (fun i => (L i).mul (z i) (w i)) = level n s z + level n s w := by
  simp only [level, rk_mul, mul_add, Finset.sum_add_distrib]

section

variable [JTheory.{u}] [G.Cone] (z : ∀ i, L i A)

theorem charge_zero : charge n R s z 0 = 0 := by
  unfold charge
  exact Finset.sum_eq_zero fun i _ => by rw [(R i).laws.J_zero_left, mul_zero]

theorem charge_shift (x : G A) (t : ℝ) :
    charge n R s z (shift x t) = charge n R s z x + t * level n s z := by
  unfold charge level
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(R i).laws.J_shift_left]
  ring

theorem charge_dilate (x : G A) {t : ℝ} (ht : 0 ≤ t) :
    charge n R s z (dilate t x) = t * charge n R s z x := by
  unfold charge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(R i).laws.J_dilate x _ ht, mul_left_comm]

theorem charge_act (e : A.Iso B) (x : G A) :
    charge n R s (fun i => (L i).act e (z i)) (G.act e x) = charge n R s z x := by
  unfold charge
  exact Finset.sum_congr rfl fun i _ => by rw [(R i).laws.J_act]

theorem charge_sum (w : ∀ i, L i B) (h : A.Same B) (x : G A) (y : G B) :
    h.sum.dim * charge n R s (fun i => (L i).sum h (z i) (w i)) (G.sum h x y) =
      A.dim * charge n R s z x + B.dim * charge n R s w y := by
  unfold charge
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, (R i).laws.J_sum]
  ring

theorem charge_mul [G.Pure] (w : ∀ i, L i B) (x : G A) (y : G B) :
    charge n R s (fun i => (L i).mul (z i) (w i)) (G.mul x y) =
      charge n R s z x + charge n R s w y + (rk x * level n s w + rk y * level n s z) := by
  unfold charge level
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(R i).laws.J_mul]
  ring

theorem continuous_charge : Continuous (charge n R s z) := by
  unfold charge
  refine continuous_finsetSum s fun i _ => continuous_const.mul ?_
  refine LipschitzWith.continuous (K := nndist (z i) 0) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff, coe_nndist, mul_comm]
  exact ⟨(R i).laws.J_lip_left _ _ _, by rw [dist_comm]; exact (R i).laws.J_lip_left _ _ _⟩

end

variable {n R s}

theorem usc_add {X : Type*} [TopologicalSpace X] {f : X → EReal} {g : X → ℝ}
    (hf : UpperSemicontinuous f) (hg : Continuous g) :
    UpperSemicontinuous fun x => f x + ↑(g x) :=
  hf.add' (EReal.continuous_coe_iff.mpr hg).upperSemicontinuous
    (fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))

theorem coe_distrib {a : ℝ} (ha : 0 ≤ a) (x y : EReal) :
    ↑a * (x + y) = ↑a * x + ↑a * y :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top _) x y

variable (H : Height G n L R) (s : Finset I)

theorem adj_eq (z : ∀ i, L i A) (x : G A) :
    H.adj s z x = H.d x + ↑(charge n R s z x) := rfl

theorem top_eq (z : ∀ i, L i A) :
    H.adjTop s z = H.top A + level n s z := rfl

variable [JTheory.{u}] [G.Cone]

omit [JTheory] [G.Cone] in
private theorem never (z : ∀ i, L i A) (x : G A) :
    H.adj s z x ≠ ⊤ :=
  EReal.add_ne_top (H.ne_top x) (EReal.coe_ne_top _)

private theorem slide (z : ∀ i, L i A) (x : G A) (t : ℝ) :
    H.adj s z (shift x t) = H.adj s z x + ↑(t * H.adjTop s z) := by
  rw [adj_eq, H.d_shift, charge_shift, adj_eq, top_eq, mul_add t (H.top A),
    EReal.coe_add, EReal.coe_add, add_add_add_comm]

private theorem adjusc (z : ∀ i, L i A) : UpperSemicontinuous (H.adj s z) :=
  usc_add (H.usc A) (continuous_charge n R s z)

/-- Concavity input used both here and in the maximal construction. -/
def CurveLaw (G : LMS C) : Prop :=
  ∀ {A} (f : G A → EReal) (c : ℝ),
    (∀ x, f x ≠ ⊤) → UpperSemicontinuous f →
    (∀ x t, f (shift x t) = f x + ↑(t * c)) → Supermodular f →
    EGeoConcave f

variable [G.Pure]

private theorem tensor (he : H.Exact) (z : ∀ i, L i A) (w : ∀ i, L i B)
    (x : G A) (y : G B) :
    H.adj s (fun i => (L i).mul (z i) (w i)) (G.mul x y) =
      H.adj s z x + H.adj s w y + ↑(rk x * H.adjTop s w + rk y * H.adjTop s z) := by
  rw [adj_eq, he.d_mul, charge_mul, adj_eq, adj_eq, top_eq, top_eq,
    add_add_add_comm (H.d x) _ (H.d y), add_assoc, add_assoc (H.d x + H.d y)]
  simp only [← EReal.coe_add]
  congr 2
  ring

private theorem bar (he : H.Exact) (z : ∀ i, L i A) (w : ∀ i, L i B)
    (x : G A) (y : G B) :
    H.adjBar s (fun i => (L i).mul (z i) (w i)) (G.mul x y) =
      H.adjBar s z x + H.adjBar s w y := by
  unfold adjBar
  simp only [sub_eq_add_neg]
  rw [tensor H s he, rk_mul, add_add_add_comm (H.adj s z x) _ (H.adj s w y),
    add_assoc]
  simp only [top_eq, H.top_mul, level_mul, ← EReal.coe_neg, ← EReal.coe_add]
  congr 2
  ring

theorem build_laws (curve : CurveLaw G) : H.Laws := by
  have conc {A} (s) (z : ∀ i, L i A) : EGeoConcave (H.adj s z) :=
    curve _ _ (H.never s z) (H.adjusc s z) (H.slide s z) (H.ref_supermod s z)
  have base (A) := curve _ _ H.ne_top (H.usc A) H.d_shift (H.supermod A)
  exact {
    adj_ne_top := H.never
    adj_zero := fun s z => by
      rw [adj_eq, H.d_zero, charge_zero, zero_add, EReal.coe_zero]
    adj_shift := fun s => H.slide s
    adj_dilate := fun s z x t ht => by
      rw [adj_eq, H.d_dilate x ht, charge_dilate n R s z x ht,
        adj_eq, coe_distrib ht, EReal.coe_mul]
    adj_act := fun s z e x => by
      rw [adj_eq, H.d_act, charge_act, adj_eq]
    adj_sum := fun s z w h x y => by
      rw [adj_eq, coe_distrib h.sum.dim_pos.le, H.d_sum, ← EReal.coe_mul,
        charge_sum, EReal.coe_add, add_add_add_comm, EReal.coe_mul, EReal.coe_mul,
        ← coe_distrib (Row.dim_pos _).le, ← coe_distrib (Row.dim_pos _).le]
      rfl
    adj_mul := fun he s => H.tensor s he
    adjBar_mul := fun he s => H.bar s he
    adj_usc := fun s => H.adjusc s
    adj_concave := conc
    concave := base
    add_le := add_le_aux (base _)
    split := neutral_split
    support := support_aux (fun i => (R i).laws.J_self)
      (fun i x y => by rw [← (R i).dist_zero y]; exact (R i).laws.J_le _ _) conc
  }

end OAI.NumberTheory.Langlands.LMS.Height

/-!
# Adjusting quadratic certificates

The cost of a Lipschitz adjustment needs to scale correctly on
doubling a reference. The norm itself may not (locals need not be pure).
Use the distance between the two one-sided paddings.
-/

universe u
namespace OAI.NumberTheory.Langlands.LMS.Height

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*}
  {G T : LMS C} {L : I → LMS C}
  {A B : Row C}

def torque (z : T A) : ℝ := dist (T.mul z (0 : T A)) (T.mul 0 z)

class TorqueLaws (C : Ac) [Tensor C] [Rows C] : Prop where
  act {T : LMS C} {A B} (e : Row.Iso A B) (z : T A) :
    torque (T.act e z) = torque z
  double {T : LMS C} {A} (z : T A) :
    torque (T.mul z z) ^ 2 = 2 * torque z ^ 2
  dist_pad {T : LMS C} {A} (x y : T A) :
    dist (T.mul x (0 : T A)) (T.mul y 0) = dist x y

variable [JTheory.{u}] [TorqueLaws C] [G.Cone] [G.Pure]

private theorem lip (R : G.Solar T) (x y : G A) (z : T A) :
    R.J y z - rk y * rk z - (R.J x z - rk x * rk z) ≤ torque z * dist x y := by
  have := R.laws.J_quad (G.mul y 0) (G.mul x 0) (T.mul z 0) (T.mul 0 z)
  rw [TorqueLaws.dist_pad, dist_comm y x] at this
  simp only [R.laws.J_mul, R.laws.J_zero_left, R.laws.J_zero_right, rk_zero] at this
  unfold torque
  linarith only [this]

def radius (R : G.Solar T) (c : ℝ) (Z : ∀ {A}, (∀ i, L i A) → T A)
    (act : ∀ {A B} (e : Row.Iso A B) (z : ∀ i, L i A),
      Z (fun i => (L i).act e (z i)) = T.act e (Z z))
    (dbl : ∀ {A} (z : ∀ i, L i A),
      Z (fun i => (L i).mul (z i) (z i)) = T.mul (Z z) (Z z)) :
    Radius fun z x => c * (R.J x (Z z) - rk x * rk (Z z)) where
  r z := |c| * torque (Z z)
  lip z x y _ := by
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h, ← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lip ..) h
    · rw [abs_of_nonpos h, dist_comm x y]
      linarith only [mul_le_mul_of_nonpos_left (lip R y x (Z z)) h]
  act z x e := by rw [act, R.laws.J_act, rk_act, rk_act]
  r_act z e := by rw [act, TorqueLaws.act]
  double z x := by rw [dbl, R.laws.J_mul, rk_mul, rk_mul]; ring
  r_double z := by rw [dbl, mul_pow, TorqueLaws.double]; ring
  scale z x t ht := by
    have hr := R.laws.J_dilate x (shift 0 1) ht.le
    simp only [R.laws.J_shift_right, R.laws.J_zero_right, zero_add, one_mul] at hr
    rw [hr, R.laws.J_dilate x _ ht.le]
    ring

theorem regular_of_empty {n : I → ℝ} {R : ∀ i, G.Solar (L i)}
    (H : Height G n L R) (h : H.Certificates ∅) :
    H.Regular := by
  classical
  intro s
  rw [← jets_iff]
  induction s using Finset.induction_on with
  | empty => exact (jets_iff ..).mpr ⟨h⟩
  | @insert i s hi ih =>
    obtain ⟨J⟩ := ih
    have heq : (H.adjBar (insert i s) : TestFn G L EReal) =
        fun {_} z x => H.adjBar s z x + ↑(n i * ((R i).J x (z i) - rk x * rk (z i))) := by
      funext A z x
      simp only [adjBar, adj, adjTop, Finset.sum_insert hi, sub_eq_add_neg, add_assoc,
        ← EReal.coe_neg, ← EReal.coe_add]
      congr 2
      ring
    rw [heq]
    exact ⟨J.add (radius (R i) (n i) (fun z => z i) (fun _ _ => rfl) (fun _ => rfl))⟩

end OAI.NumberTheory.Langlands.LMS.Height
