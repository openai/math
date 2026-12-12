module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Profile
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

/-!
# Rescaling a basis by its weights

Multiply each basis vector of weight `w` by the `w`-th power of a common scalar. The bounds on
a profile and its maps in these coordinates allow polynomial growth in the original
coordinates. This change of basis is used for monodromy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization Matrix

variable {ι I J P : Type*} {u : Ultrafilter ι}

section

variable [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]

/-- Weight diagonal. -/
def beam (w : I → ℕ) : Rˣ →* GL I R :=
  Groups.weightDiag (fun i => (w i : ℤ))

lemma beam_val (w : I → ℕ) (a : Rˣ) :
    (beam w a).val = diagonal (fun i => a.val ^ w i) := by
  unfold beam
  simp only [Groups.weightDiag_val, zpow_natCast, Units.val_pow_eq_pow_val]

lemma map_beam {S : Type*} [CommRing S] (f : R →+* S) (w : I → ℕ) (a : Rˣ) :
    GeneralLinearGroup.map f (beam w a) =
      beam w (Units.map f.toMonoidHom a) :=
  Groups.map_weightDiag _ _ _

end

namespace LogScale

/-- The scalar represented by the height function. -/
def pulse (K : LogScale u) : (UltraGerm u ℂ)ˣ :=
  Units.mk0 (seqGerm u (fun i => (K.height i : ℂ))) (by
    intro h
    obtain ⟨_,e,hp⟩ := ((Germ.coe_eq.mp h).and
      (K.grows.eventually (eventually_gt_atTop 0))).exists
    exact hp.ne' (Complex.ofReal_eq_zero.mp e))

lemma pulse_val (K : LogScale u) :
    K.pulse.val = seqGerm u (fun i => (K.height i : ℂ)) := rfl

lemma mild_pulse (K : LogScale u) : K.log.Mild K.pulse.val := by
  refine ⟨1,one_pos,(K.bound_log _ _).mpr ?_⟩
  filter_upwards [K.grows.eventually (eventually_ge_atTop 0)] with i h
  simp [abs_of_nonneg h]

lemma low_pulse_inv (K : LogScale u) : K.log.Low K.pulse⁻¹.val := by
  refine ⟨1,one_pos,?_⟩
  rw [Units.val_inv_eq_inv_val, pulse_val]
  refine (K.bound_log (fun i => (K.height i : ℂ)⁻¹) _).mpr ?_
  filter_upwards [K.grows.eventually (eventually_ge_atTop 0)] with i h
  simp [abs_of_nonneg h, Real.rpow_neg h]

lemma All.stepUp {r s : LogScale u} {A : Type*} [Norm A]
    {M : Matrix I J (UltraGerm u A)} (h : r.All .mild M)
    (hrs : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.All .sub M :=
  fun i j => (h i j).stepUp hrs

variable [Fintype I] [DecidableEq I]

lemma All.beam {r : LogScale u} {q : Regime} {a : (UltraGerm u ℂ)ˣ}
    (w : I → ℕ) (hone : r.Good q (1 : UltraGerm u ℂ)) (ha : r.Good q a.val) :
    r.All q (beam w a).val := by
  rw [beam_val]
  intro i j
  rw [diagonal_apply]
  split
  · induction w i with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact ih.mul ha
  · exact r.good_zero

/-- An automorphism guarded for both directions. -/
structure Guard (r : LogScale u) (q : Regime) (a : GL I (UltraGerm u ℂ)) : Prop where
  val : r.All q a.val
  rev : r.All q a⁻¹.val

namespace Guard

variable {r s : LogScale u} {q : Regime} {a b : GL I (UltraGerm u ℂ)}

lemma mul (ha : r.Guard q a) (hb : r.Guard q b) :
    r.Guard q (a * b) :=
  ⟨ha.val.mul hb.val, by rw [_root_.mul_inv_rev]; exact hb.rev.mul ha.rev⟩

lemma inv (ha : r.Guard q a) : r.Guard q a⁻¹ :=
  ⟨ha.rev, by rw [inv_inv]; exact ha.val⟩

lemma one : r.Guard .sub (1 : GL I (UltraGerm u ℂ)) :=
  ⟨All.sub_one, All.sub_one⟩

lemma toMild (ha : r.Guard q a) : r.Guard .mild a :=
  ⟨ha.val.toMild, ha.rev.toMild⟩

lemma stepUp (ha : r.Guard .mild a)
    (hrs : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.Guard .sub a :=
  ⟨ha.val.stepUp hrs, ha.rev.stepUp hrs⟩

lemma beam {x : (UltraGerm u ℂ)ˣ} (w : I → ℕ) (hone : r.Good q (1 : UltraGerm u ℂ))
    (hx : r.Good q x.val) (hx' : r.Good q x⁻¹.val) : r.Guard q (beam w x) :=
  ⟨All.beam w hone hx, by rw [← map_inv]; exact All.beam w hone hx'⟩

end Guard
end LogScale

/-- Choice of a growth-rate unit. -/
structure WeightScale (K : LogScale u) where
  base : (UltraGerm u ℂ)ˣ
  sub_ratio : K.log.Sub (base / K.pulse).val
  sub_ratio' : K.log.Sub (K.pulse / base).val

def LogScale.dial (K : LogScale u) : WeightScale K :=
  ⟨K.pulse,
    by rw [div_self']; exact K.log.sub_one,
    by rw [div_self']; exact K.log.sub_one⟩

variable {K S : LogScale u}
variable [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J] [DecidableEq P]

namespace WeightScale

variable (d e : WeightScale K)

lemma mild : K.log.Mild d.base.val := by
  rw [← div_mul_cancel d.base K.pulse]
  exact d.sub_ratio.toMild.mul K.mild_pulse

lemma low_inv : K.log.Low d.base⁻¹.val := by
  rw [← inv_mul_cancel_left K.pulse d.base⁻¹, ← div_eq_mul_inv]
  exact K.low_pulse_inv.low_mul d.sub_ratio'

lemma ratio : K.log.Sub (d.base / e.base).val := by
  rw [← div_mul_div_cancel d.base K.pulse e.base]
  exact d.sub_ratio.mul e.sub_ratio'

/-- Matrix with diagonal entries `base ^ w`. -/
def D (w : I → ℕ) : GL I (UltraGerm u ℂ) :=
  beam w d.base

lemma mild_D (w : I → ℕ) : K.log.Guard .mild (d.D w) :=
  LogScale.Guard.beam _ K.log.mild_one d.mild d.low_inv.toSub.toMild

lemma cmp_D (w : I → ℕ) : K.log.Guard .sub ((d.D w)⁻¹ * e.D w) := by
  rw [D, D, ← map_inv, ← map_mul, mul_comm _ e.base, ← div_eq_mul_inv]
  exact LogScale.Guard.beam _ K.log.sub_one (e.ratio d)
    (by rw [inv_div]; exact d.ratio e)

variable (w : I → ℕ) (v : J → ℕ)

/-- Change to scaled basis. -/
def turn (M : Matrix J I (UltraGerm u ℂ)) : Matrix J I (UltraGerm u ℂ) :=
  (d.D v)⁻¹.val * M * (d.D w).val

lemma turn_apply (M : Matrix J I (UltraGerm u ℂ)) (i : J) (j : I) :
    d.turn w v M i j = d.base⁻¹.val ^ v i * M i j * d.base.val ^ w j := by
  unfold turn D
  rw [← map_inv, beam_val, beam_val, mul_diagonal, diagonal_mul]

lemma turn_one : d.turn w w 1 = 1 := by
  rw [turn, Matrix.mul_one]
  exact Units.inv_mul _

lemma turn_mul (t : P → ℕ) (M : Matrix J P (UltraGerm u ℂ)) (N : Matrix P I (UltraGerm u ℂ)) :
    d.turn w v (M * N) = d.turn t v M * d.turn w t N := by
  unfold turn
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (d.D t).val, Units.mul_inv, Matrix.one_mul]

lemma turn_add (M N : Matrix J I (UltraGerm u ℂ)) :
    d.turn w v (M + N) = d.turn w v M + d.turn w v N := by
  unfold turn
  rw [Matrix.mul_add, Matrix.add_mul]

lemma turn_smul (a : UltraGerm u ℂ) (M : Matrix J I (UltraGerm u ℂ)) :
    d.turn w v (a • M) = a • d.turn w v M := by
  unfold turn
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma undo_turn (M : Matrix J I (UltraGerm u ℂ)) :
    (d.D v).val * d.turn w v M * (d.D w)⁻¹.val = M := by
  unfold turn
  rw [← Matrix.mul_assoc _ _ (d.D w).val, ← Matrix.mul_assoc _ _ M, Units.mul_inv,
    Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma turn_swing {M : Matrix J I (UltraGerm u ℂ)}
    (h : K.log.All .sub (d.turn w v M)) :
    K.log.All .sub (e.turn w v M) := by
  rw [← d.undo_turn w v M]
  rw [turn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (d.D w)⁻¹.val]
  exact ((e.cmp_D d v).val.mul h).mul (d.cmp_D e w).val

lemma turn_sub {M : Matrix J I (UltraGerm u ℂ)}
    (h : K.log.All .sub M) (hw : PreservesWeights w v M) :
    K.log.All .sub (d.turn w v M) := by
  intro i j
  rw [turn_apply]
  by_cases hle : w j ≤ v i
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hle
    rw [mul_right_comm, hn, pow_add, mul_comm _ (_ ^ n), mul_assoc _ _ (d.base.val ^ _),
      ← mul_pow, Units.inv_mul, one_pow, mul_one]
    have hp (k : ℕ) : K.log.Sub (d.base⁻¹.val ^ k) := by
      induction k with
      | zero => rw [pow_zero]; exact K.log.sub_one
      | succ k ih => rw [pow_succ]; exact ih.mul d.low_inv.toSub
    exact (hp _).mul (h i j)
  · rw [hw (by beta_reduce; omega), mul_zero, zero_mul]
    exact K.log.good_zero

/-- Change to scaled basis. -/
def dress (a : GL I (UltraGerm u ℂ)) : GL I (UltraGerm u ℂ) :=
  (d.D w)⁻¹ * a * d.D w

lemma dress_val (a : GL I (UltraGerm u ℂ)) :
    (d.dress w a).val = d.turn w w a.val := rfl

lemma dress_inv (a : GL I (UltraGerm u ℂ)) :
    d.dress w a⁻¹ = (d.dress w a)⁻¹ := by
  unfold dress
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]

lemma dress_mul (a b : GL I (UltraGerm u ℂ)) :
    d.dress w (a * b) = d.dress w a * d.dress w b :=
  Units.ext <| d.turn_mul w w w a.val b.val

lemma undress (a : GL I (UltraGerm u ℂ)) :
    d.D w * d.dress w a * (d.D w)⁻¹ = a :=
  Units.ext <| d.undo_turn w w a.val

lemma dress_swing {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub (d.dress w a)) :
    K.log.Guard .sub (e.dress w a) :=
  ⟨d.turn_swing e _ _ h.val, by
    rw [← dress_inv]
    exact d.turn_swing e _ _ ((d.dress_inv w a) ▸ h.rev :
      K.log.All .sub (d.dress w a⁻¹).val)⟩

lemma dress_sub {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub a) (hw : PreservesWeights w w a.val) :
    K.log.Guard .sub (d.dress w a) :=
  ⟨d.turn_sub _ _ h.val hw, by
    rw [← dress_inv]; exact d.turn_sub _ _ h.rev hw.inv⟩

lemma mild_of_dress {a : GL I (UltraGerm u ℂ)} (h : K.log.Guard .sub (d.dress w a)) :
    K.log.Guard .mild a := by
  rw [← d.undress w a]
  exact ((d.mild_D w).mul h.toMild).mul (d.mild_D w).inv

end WeightScale

namespace Profile

/-- Broader version which allows polynomial-sized dormant coordinates:
their scaled versions are required to be subpower as before. -/
structure ScaledTame (d : WeightScale K) (S : LogScale u) (N : ℕ) (X : Profile u I) : Prop where
  wt_le : ∀ i, X.wt i ≤ N
  act_le : ∀ i, X.act.degree i ≤ N
  dorm_le : ∀ i, X.dorm.degree i ≤ N
  act : S.Guard .mild X.act.basis
  dorm : K.log.Guard .sub (d.dress X.wt X.dorm.basis)

/-- Broader version which allows polynomial-sized matrices. -/
structure ScaledArrow (d : WeightScale K) (S : LogScale u) (X : Profile u I) (Y : Profile u J)
    (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  bound : K.log.All .sub (d.turn X.wt Y.wt (M.map (glow u)))
  act : ∀ i j, X.act.degree j < Y.act.degree i →
    K.Tiny (X.act.Twist Y.act (M.map (glow u)) i j)
  dorm : ∀ i j, X.dorm.degree j < Y.dorm.degree i →
    S.Low (X.dorm.Twist Y.dorm (M.map (glow u)) i j)

variable {d : WeightScale K}
variable {N : ℕ} {X : Profile u I} {Y : Profile u J}
variable {M : Matrix J I (UltraGerm u ℤ)}

lemma ScaledTame.swing (h : X.ScaledTame d S N) (e : WeightScale K) : X.ScaledTame e S N :=
  ⟨h.wt_le, h.act_le, h.dorm_le, h.act, d.dress_swing e _ h.dorm⟩

lemma ScaledTame.mild (h : X.ScaledTame d S N) :
    K.log.Guard .mild X.dorm.basis :=
  d.mild_of_dress _ h.dorm

lemma Tame.dial (h : X.Tame K S N) (e : WeightScale K) : X.ScaledTame e S N :=
  ⟨h.wt_le, h.act_le, h.dorm_le, ⟨h.act_mat,h.act_coor⟩,
    e.dress_sub _ ⟨h.dorm_mat,h.dorm_coor⟩ h.dorm_gate⟩

lemma ScaledArrow.swing (h : X.ScaledArrow d S Y M) (e : WeightScale K) :
    X.ScaledArrow e S Y M :=
  ⟨d.turn_swing e _ _ h.bound, h.act, h.dorm⟩

lemma Arrow.dial (h : X.Arrow K S Y M) (e : WeightScale K) : X.ScaledArrow e S Y M where
  bound := e.turn_sub _ _ h.bound.glow (by
    intro i j hij
    rw [Matrix.map_apply, h.wt hij, map_zero])
  act := h.act
  dorm := h.dorm

lemma ScaledArrow.one : X.ScaledArrow d S X 1 :=
  Arrow.one.dial _

end Profile

/-! ## Constructing dials -/

/-- Passing sequence of units to germs. -/
def unitGerm (u : Ultrafilter ι) {R : Type*} [Monoid R] (x : ι → Rˣ) : (UltraGerm u R)ˣ :=
  ⟨seqGerm u (fun i => (x i).val), seqGerm u (fun i => ((x i)⁻¹).val),
    Germ.coe_eq.mpr (.of_forall fun i => Units.mul_inv (x i)),
    Germ.coe_eq.mpr (.of_forall fun i => Units.inv_mul (x i))⟩

lemma matrixGerm_beam (u : Ultrafilter ι) {R : Type*} [CommRing R]
    (x : ι → Rˣ) (w : I → ℕ) :
    matrixGerm u (fun i => (beam w (x i)).val) = (beam w (unitGerm u x)).val := by
  simp only [beam_val]
  ext i j
  simp only [matrixGerm_apply, diagonal_apply]
  split
  · rfl
  · rfl

lemma LogScale.sub_pulse (K : LogScale u) : K.Sub K.pulse.val := by
  rw [pulse_val, sub_seqGerm]
  intro c hc
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (K.grows.const_mul_atTop hc)).eventually (ge_mem_nhds hc)
  filter_upwards [h, K.grows.eventually (eventually_ge_atTop 0)] with i hi hi'
  simp only [Function.comp_apply, pow_one, Real.exp_neg, ← div_eq_mul_inv] at hi
  have := (div_le_iff₀ (Real.exp_pos _)).mp hi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi']
  exact le_of_mul_le_mul_left this hc

lemma LogScale.sub_pulse_inv (K : LogScale u) : K.Sub K.pulse⁻¹.val := by
  rw [Units.val_inv_eq_inv_val, pulse_val]
  refine K.sub_of_bounded (x := fun i => (K.height i : ℂ)⁻¹) 1 ?_
  filter_upwards [K.grows.eventually (eventually_ge_atTop 1)] with i h
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact inv_le_one_of_one_le₀ (h.trans (le_abs_self _))

/-- Using `k * log k` per weight. -/
def LogScale.tall (K : LogScale u) : WeightScale K where
  base := K.pulse * K.log.pulse
  sub_ratio := by
    rw [mul_div_cancel_left]
    exact K.log.sub_pulse
  sub_ratio' := by
    rw [← inv_div, mul_div_cancel_left]
    exact K.log.sub_pulse_inv

lemma LogScale.tall_eq (K : LogScale u) (x : ι → ℂˣ)
    (h : ∀ᶠ i in u, (x i).val = K.height i * K.log.height i) :
    K.tall.base = unitGerm u x :=
  Units.ext (Germ.coe_eq.mpr h).symm

/-- Passing a sequence of automorphisms to germs. -/
def linearGerm (u : Ultrafilter ι) {R : Type*} [CommRing R] :
    (ι → GL I R) →* GL I (UltraGerm u R) where
  toFun a := ⟨matrixGerm u (fun i => (a i).val), matrixGerm u (fun i => (a i)⁻¹.val),
    by rw [← matrixGerm_mul]; simpa only [Units.mul_inv] using matrixGerm_one (I := I) (A := R) u,
    by rw [← matrixGerm_mul]; simpa only [Units.inv_mul] using matrixGerm_one (I := I) (A := R) u⟩
  map_one' := Units.ext (matrixGerm_one u)
  map_mul' a b := Units.ext (matrixGerm_mul u (fun i => (a i).val) (fun i => (b i).val))

section

variable (u : Ultrafilter ι) {R : Type*} [CommRing R] (a b : ι → GL I R)

lemma linearGerm_val : (linearGerm u a).val = matrixGerm u (fun i => (a i).val) := rfl

lemma linearGerm_mul : linearGerm u (fun i => a i * b i) = linearGerm u a * linearGerm u b :=
  map_mul (linearGerm u) a b

lemma linearGerm_inv : linearGerm u (fun i => (a i)⁻¹) = (linearGerm u a)⁻¹ :=
  map_inv (linearGerm u) a

lemma linearGerm_congr {u : Ultrafilter ι} {a b : ι → GL I R} (h : a =ᶠ[u] b) : linearGerm u a = linearGerm u b :=
  Units.ext (matrixGerm_congr (h.mono fun _ => congrArg Units.val))

lemma linearGerm_beam (x : ι → Rˣ) (w : I → ℕ) :
    linearGerm u (fun i => beam w (x i)) = beam w (unitGerm u x) :=
  Units.ext (matrixGerm_beam u x w)

end

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
