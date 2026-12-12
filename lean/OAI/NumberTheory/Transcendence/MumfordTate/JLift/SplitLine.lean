module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitStatement
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitNewton
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Lines on the cycle

Basic calculus and Hausdorffness of H¹ of O(-1). And finer structure
of this cohomology group relating it to Teichmüller classes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

variable {p : ℕ} [Fact p.Prime]

variable (M : Model p) (h : ℕ)

abbrev Line := ZMod h → M.Lˣ

def standard (d : ℤ) : Line M h := fun i =>
  Units.mk0 ((p : M.L) ^ (if i+1 = 0 then d else 0)) (zpow_ne_zero _ (NeZero.ne _))

lemma standard_apply (d : ℤ) (i : ZMod h) :
    (standard M h d i : M.L) = (p : M.L) ^ (if i+1 = 0 then d else 0) := rfl

lemma standard_zero : standard M h 0 = 1 := by ext; simp [standard_apply]

lemma standard_add (d e : ℤ) :
    standard M h (d+e) = standard M h d * standard M h e := by
  ext i
  simp only [standard_apply, Pi.mul_apply, Units.val_mul]
  split
  · exact zpow_add₀ (NeZero.ne _) _ _
  · simp

lemma standard_neg (d : ℤ) : standard M h (-d) = (standard M h d)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← standard_add, neg_add_cancel, standard_zero]

variable {M h}

lemma hi_ne {x : M.A} (hx : x ≠ 0) : M.hi x ≠ 0 :=
  (map_ne_zero_iff _ M.hi_injective).mpr hx

lemma lo_ne {x : M.A} (hx : x ≠ 0) : M.lo x ≠ 0 :=
  (map_ne_zero_iff _ M.lo_injective).mpr hx

lemma cycle_induction [NeZero h] {P : ZMod h → Prop} {i : ZMod h} (hi : P i)
    (step : ∀ j, P j → P (j+1)) : ∀ j, P j := by
  have go (n : ℕ) : P (i+n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact step _ ih
  intro j
  simpa using go (j-i).val

namespace Line

def Section (L : Line M h) (x : ZMod h → M.A) :=
  ∀ i, M.hi (x i) = (L i : M.L) * M.lo (x (i+1))

def ratio (x : ZMod h → M.A) (hx : ∀ i, x i ≠ 0) : Line M h :=
  fun i => Units.mk0 (M.hi (x i) / M.lo (x (i+1)))
    (div_ne_zero (hi_ne (hx i)) (lo_ne (hx _)))

lemma ratio_val (x : ZMod h → M.A) (hx : ∀ i, x i ≠ 0) (i) :
    (ratio x hx i : M.L) = M.hi (x i) / M.lo (x (i+1)) := rfl

lemma ratio_section (x : ZMod h → M.A) (hx : ∀ i, x i ≠ 0) :
    (ratio x hx).Section x := fun i => by rw [ratio_val, div_mul_cancel₀ _ (lo_ne (hx _))]

variable {L K : Line M h} {x y : ZMod h → M.A}

lemma Section.mul (hx : L.Section x) (hy : K.Section y) :
    Section (L*K) (x*y) := fun i => by
  simp only [Pi.mul_apply, map_mul, hx i, hy i, Units.val_mul]
  ring

lemma Section.pow (hx : L.Section x) (n : ℕ) :
    Section (L^n) (x^n) := fun i => by
  simp [hx i, mul_pow]

lemma Section.eq_ratio (hx : L.Section x) (hne : ∀ i, x i ≠ 0) :
    L = ratio x hne := by
  ext i
  rw [ratio_val]
  exact (eq_div_iff (lo_ne (hne _))).mpr (hx i).symm

variable [NeZero h]

lemma Section.nowhere (hx : L.Section x) (hne : x ≠ 0) : ∀ i, x i ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact cycle_induction hi fun j hj bad => hi_ne hj (by rw [hx, bad, map_zero, mul_zero])

def degree (L : Line M h) := ∑ i, M.pivot (L i)

@[simp] lemma degree_one : degree (1 : Line M h) = 0 := by simp [degree, M.pivot_one]

@[simp] lemma degree_mul (L K : Line M h) :
    degree (L*K) = L.degree + K.degree := by
  simp [degree, M.pivot_mul, Finset.sum_add_distrib]

@[simp] lemma degree_inv (L : Line M h) :
    degree L⁻¹ = -L.degree := by rw [eq_neg_iff_add_eq_zero, ← degree_mul, inv_mul_cancel, degree_one]

@[simp] lemma degree_div (L K : Line M h) :
    degree (L/K) = L.degree - K.degree := by simp [div_eq_mul_inv, sub_eq_add_neg]

@[simp] lemma degree_pow (L : Line M h) (n : ℕ) :
    degree (L^n) = n * L.degree := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

@[simp] lemma degree_standard (d : ℤ) : (standard M h d).degree = d := by
  simp only [degree, standard_apply, M.pivot_p_zpow]
  simp [add_eq_zero_iff_eq_neg]

lemma degree_ratio (x : ZMod h → M.A) (hx : ∀ i, x i ≠ 0) :
    (ratio x hx).degree = ∑ i, (M.pivot (M.hi (x i)) - M.pivot (M.lo (x i))) := by
  simp only [degree, ratio_val, M.pivot_div (hi_ne (hx _)) (lo_ne (hx _)),
    Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight 1) (fun i => M.pivot (M.lo (x i)))

lemma Section.nonneg (hx : L.Section x) (hne : x ≠ 0) : 0 ≤ L.degree := by
  rw [hx.eq_ratio (hx.nowhere hne), degree_ratio]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (M.pivot_lo_le_hi _)

lemma degree_ratio_unit (x : ZMod h → M.A) (hx : ∀ i, IsUnit (x i)) :
    (ratio x fun i => (hx i).ne_zero).degree = 0 := by
  rw [degree_ratio]
  exact Finset.sum_eq_zero fun i _ =>
    sub_eq_zero.mpr ((M.unit_iff (hx i).ne_zero).mp (hx i)).symm

lemma unit_section (hd : L.degree = 0) :
    ∃ x, (∀ i, IsUnit (x i)) ∧ L.Section x :=
  M.solve_unit _ (fun i => (L i).ne_zero) hd

lemma Section.transport (hx : L.Section x) (hd : L.degree = K.degree) :
    ∃ u, (∀ i, IsUnit (u i)) ∧ K.Section (u*x) := by
  obtain ⟨u, hu, su⟩ := unit_section (L := K/L) (by simp [hd])
  exact ⟨u, hu, by simpa using su.mul hx⟩

/-- Section cutting out a point. -/
lemma cuts (hd : L.degree = 1) :
    ∃ w, (∀ i, w i ≠ 0) ∧ L.Section w ∧
      ∀ x : ZMod h → M.A, w ∣ x ↔ M.θ (x 0) = 0 := by
  let s (i : ZMod h) := if i = 0 then M.t else 1
  have hs (i) : s i ≠ 0 := by dsimp [s]; split; exact M.t_ne; exact one_ne_zero
  obtain ⟨u, hu, sec⟩ := (ratio_section s hs).transport (K := L) (by
    rw [degree_ratio, hd, Finset.sum_eq_single 0]
    · simp [s, M.pivot_hi_t]
    · intro i _ hi; simp [s, hi]
    · simp)
  refine ⟨_, fun i => mul_ne_zero (hu i).ne_zero (hs i), sec, fun x => ?_⟩
  rw [← M.dvd_iff]
  constructor
  · rintro ⟨y, rfl⟩
    simp [s]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro hx
    have hdiv (i) : (u*s) i ∣ x i := by
      rw [Pi.mul_apply, (hu i).mul_left_dvd]
      by_cases h : i = 0
      · simpa [s, h] using hx
      · simp [s, h]
    choose y hy using hdiv
    exact ⟨y, funext hy⟩

lemma exists_section (hd : 0 ≤ L.degree) : ∃ x, L.Section x ∧ x ≠ 0 := by
  obtain ⟨w, hw, sw, -⟩ := cuts (degree_standard (M := M) (h := h) 1)
  obtain ⟨u, hu, su⟩ := (sw.pow L.degree.toNat).transport (K := L)
    (by simp [Int.toNat_of_nonneg hd])
  exact ⟨_, su, fun e => mul_ne_zero (hu 0).ne_zero
    (pow_ne_zero L.degree.toNat (hw 0)) (congrFun e 0)⟩


def delta (L : Line M h) : (ZMod h → M.A) →L[ℚ_[p]] (ZMod h → M.L) where
  toFun x i := M.hi (x i) - L i * M.lo (x (i+1))
  map_add' x y := by ext; simp [mul_add]; abel
  map_smul' c x := by ext; simp [smul_sub]
  cont := by
    apply continuous_pi
    intro i
    apply Continuous.sub
    · exact Continuous.comp' M.continuous_hi (continuous_apply i)
    · exact continuous_const.mul (Continuous.comp' M.continuous_lo (continuous_apply (i+1)))

omit [NeZero h] in
lemma delta_apply (L : Line M h) (x : ZMod h → M.A) (i) :
    L.delta x i = M.hi (x i) - L i * M.lo (x (i+1)) := rfl

omit [NeZero h] in
lemma delta_eq_zero : L.delta x = 0 ↔ L.Section x := by
  simp [funext_iff, delta_apply, sub_eq_zero, Section]

lemma surjective_delta (hd : 0 ≤ L.degree) : Function.Surjective L.delta := fun c => by
  obtain ⟨x, hx⟩ := M.solve_add _ (fun i => (L i).ne_zero) hd c
  exact ⟨x, funext hx⟩

open Arith.Local

lemma scalar_norm_le (M : Model p) (c : unram p) :
    ‖M.scalar c‖ ≤ ‖M.lo (M.scalar c)‖ := by
  by_cases hc : c = 0
  · simp [hc]
  have hi : 1 ≤ ‖M.lo (M.scalar c)‖ * ‖M.scalar c⁻¹‖ := calc
    1 = ‖M.lo (M.scalar c)‖ * ‖M.lo (M.scalar c⁻¹)‖ := by
      rw [← norm_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, norm_one]
    _ ≤ _ := by rw [M.norm_A]; gcongr; exact le_max_left _ _
  rw [M.norm_scalar, norm_inv, ← div_eq_mul_inv] at hi
  rw [M.norm_scalar]
  exact (one_le_div (norm_pos_iff.mpr hc)).mp hi

lemma norm_constant (hx : Section 1 x) : ‖M.θ (x 0)‖ = ‖x‖ := by
  have rel (i) : M.hi (x i) = M.lo (x (i+1)) := by simpa using hx i
  have sc := M.constant x rel
  obtain ⟨c, hc⟩ := sc 0
  rw [hc, M.θ_scalar, norm_algebraMap', ← M.norm_scalar, ← hc]
  refine le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  refine cycle_induction (i := 0) le_rfl fun i hi => ?_
  refine le_trans ?_ hi
  rw [M.norm_A (x i), rel]
  obtain ⟨c', hc'⟩ := sc (i+1)
  rw [hc']
  exact (scalar_norm_le M c').trans (le_max_right _ _)

/-- Image under Δ for the trivial line, restricted at one evaluation, is closed. -/
lemma closed_restricted (M : Model p) (h : ℕ) [NeZero h] :
    IsClosed (delta (1 : Line M h) '' {x | M.θ (x 0) = 0}) := by
  let D := delta (1 : Line M h)
  let ev : (ZMod h → M.A) → ℂ_[p] := fun x => M.θ (x 0)
  let j (x : D.ker) := ev x
  have iso : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [j, ev]
    rw [← map_sub]
    exact norm_constant (delta_eq_zero.mp (x-y).property)
  have := D.isClosed_ker
  apply (D.isQuotientMap (surjective_delta (by simp))).isClosed_preimage.mp
  suffices D ⁻¹' (D '' {x | M.θ (x 0) = 0}) = ev ⁻¹' Set.range j by
    rw [this]
    exact iso.isClosedEmbedding.isClosed_range.preimage (M.continuous_θ.comp' (continuous_apply 0))
  ext x
  change (∃ y, M.θ (y 0) = 0 ∧ D y = D x) ↔ ∃ z : D.ker, M.θ (z.val 0) = M.θ (x 0)
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨x-y, by change D _ = 0; rw [map_sub, he, sub_self]⟩, by simp [hy]⟩
  · rintro ⟨z, hz⟩
    exact ⟨x-z.val, by simp [hz], by rw [map_sub, show D z = 0 from z.property, sub_zero]⟩

lemma closed_degree_neg_one (hd : L.degree = -1) : IsClosed (Set.range L.delta) := by
  obtain ⟨w, hw, sw, cutsw⟩ := cuts (L := L⁻¹) (by simp [hd])
  let f (x : ZMod h → M.L) (i) := M.hi (w i) * x i
  have fc : Continuous f :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have fi : Function.Injective f := fun _ _ e =>
    funext fun i => mul_left_cancel₀ (hi_ne (hw i)) (congrFun e i)
  have twist (x) : delta (1 : Line M h) (w*x) = f (L.delta x) := by
    ext i
    simp [delta_apply, f, sw i]
    field_simp
  have ran : Set.range L.delta = f ⁻¹' (delta (1 : Line M h) '' {x | M.θ (x 0) = 0}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨w*x, (cutsw _).mp (dvd_mul_right _ _), twist x⟩
    · rintro ⟨x, hx, e⟩
      obtain ⟨z, rfl⟩ := (cutsw x).mpr hx
      exact ⟨z, fi ((twist z).symm.trans e)⟩
  rw [ran]
  exact (closed_restricted M h).preimage fc

end Line

variable (M h)

/-- Coboundaries for the standard degree -1 line. -/
def boundaries : Submodule ℚ_[p] (ZMod h → M.L) := (standard M h (-1)).delta.range

instance [NeZero h] : IsClosed (boundaries M h : Set (ZMod h → M.L)) :=
  Line.closed_degree_neg_one (Line.degree_standard (-1))

/-- H¹ of O(-1). -/
abbrev H := (ZMod h → M.L) ⧸ boundaries M h

def classOf : (ZMod h → M.L) →L[ℚ_[p]] H M h := (boundaries M h).mkQL

def edge {h : ℕ} (i : ZMod h) : M.L →L[ℚ_[p]] H M h :=
  (classOf M h).comp (ContinuousLinearMap.single ℚ_[p] (fun _ => M.L) i)

variable {M h}

lemma class_eq_zero {c : ZMod h → M.L} :
    classOf M h c = 0 ↔ ∃ x, (standard M h (-1)).delta x = c :=
  Submodule.Quotient.mk_eq_zero _

lemma class_single (i : ZMod h) (x) :
    classOf M h (Pi.single i x) = edge M i x := rfl

lemma edge_slide (i : ZMod h) (x : M.A) :
    edge M (i+1) (M.hi x) = edge M i (standard M h (-1) i * M.lo x) := by
  rw [← class_single, ← class_single, ← sub_eq_zero, ← map_sub, class_eq_zero]
  refine ⟨Pi.single (i+1) x, ?_⟩
  ext j
  rw [Line.delta_apply, Pi.sub_apply]
  congr 1
  · by_cases j = i+1 <;> simp [*]
  · by_cases j = i <;> simp [*]

variable [NeZero h]

lemma class_edges (c : ZMod h → M.L) :
    classOf M h c = ∑ i, edge M i (c i) := by
  simp [← class_single, ← map_sum]
  congr 1
  ext
  simp

lemma class_le (c : ZMod h → M.L) : ‖classOf M h c‖ ≤ ‖c‖ :=
  Submodule.Quotient.norm_mk_le _ _

lemma edge_le (i : ZMod h) (x : M.L) : ‖edge M i x‖ ≤ ‖x‖ := by
  simpa [class_single, Pi.norm_single] using class_le (Pi.single i x)

lemma lift_small {x : H M h} {r : ℝ} (hx : ‖x‖ < r) :
    ∃ c, classOf M h c = x ∧ ‖c‖ < r := by
  obtain ⟨c, hc, hlt⟩ := Submodule.Quotient.norm_mk_lt x (sub_pos.mpr hx)
  exact ⟨c, hc, by simpa using hlt⟩

open IsUltrametricDist

instance : IsUltrametricDist (H M h) := by
  refine isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  by_contra! hh
  obtain ⟨c, rfl, hc⟩ := lift_small (max_lt_iff.mp hh).1
  obtain ⟨d, rfl, hd⟩ := lift_small (max_lt_iff.mp hh).2
  rw [← map_add] at hc hd
  exact (max_lt hc hd).not_ge ((class_le _).trans (norm_add_le_max ..))

section
omit [NeZero h]

/-- Teichmüller, as seen on the low boundary. -/
def bump (M : Model p) : M.F →*₀ M.L where
  toFun x := M.lo (M.teich x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp

lemma bump_apply (x : M.F) : bump M x = M.lo (M.teich x) := rfl

lemma norm_bump (x : M.F) : ‖bump M x‖ = ‖x‖ ^ M.r := M.norm_teich x

lemma p_act {B : Type*} [Field B] [Algebra ℚ_[p] B] (n : ℤ) (x : B) :
    ((p : ℚ_[p]) ^ n) • x = (p : B) ^ n * x := by
  rw [Algebra.smul_def, map_zpow₀, map_natCast]

lemma edge_fr (i : ZMod h) (x : M.F) :
    edge M (i+1) (bump M (fr p 1 x)) =
      ((p : ℚ_[p]) ^ (if i+1 = 0 then (-1:ℤ) else 0)) • edge M i (bump M x) := by
  rw [bump_apply, fr_one, ← M.hi_teich, edge_slide, standard_apply,
    ← p_act, map_smul, bump_apply]

/-- Teichmüller class. -/
def theta (M : Model p) (h : ℕ) (x : M.F) := edge M (0 : ZMod h) (bump M x)

@[simp] lemma theta_zero : theta M h 0 = 0 := by simp [theta]

end

lemma edge_fr_iter (n : ℕ) (hn : n ≤ h) (x : M.F) :
    edge M (n : ZMod h) (bump M (fr p n x)) =
      ((p : ℚ_[p]) ^ (if n = h then (-1:ℤ) else 0)) • theta M h x := by
  induction n with
  | zero => simp [NeZero.ne', fr_zero, theta]
  | succ n ih =>
    have hn' : n < h := hn
    have endpt : (n : ZMod h) + 1 = 0 ↔ n+1 = h := by
      rw [← Nat.cast_succ, ZMod.natCast_eq_zero_iff]
      exact ⟨fun hd => le_antisymm hn (Nat.le_of_dvd (by omega) hd), fun he => dvd_of_eq he.symm⟩
    rw [Nat.cast_succ, Nat.cast_succ, add_comm (n:ℤ), fr_add, edge_fr, ih hn'.le,
      ite_eq_right hn'.ne, zpow_zero, one_smul]
    simp only [endpt]

lemma edge_theta (i : ZMod h) (x : M.F) :
    edge M i (bump M x) = theta M h (fr p (-i.val) x) := by
  simpa [← fr_add, fr_zero, i.val_lt.ne] using
    edge_fr_iter _ i.val_lt.le (fr p (-i.val) x)

lemma p_theta (x : M.F) :
    (p : ℚ_[p]) • theta M h x = theta M h (fr p (-h) x) := by
  have e := edge_fr_iter h le_rfl (fr p (-h) x)
  rw [← fr_add, add_neg_cancel, fr_zero, ZMod.natCast_self, ite_eq_left rfl, zpow_neg,
    zpow_one] at e
  rw [theta, e, smul_inv_smul₀ (NeZero.ne _)]

lemma pztheta (n : ℤ) (x : M.F) :
    ((p : ℚ_[p]) ^ n) • theta M h x = theta M h (fr p (-h*n) x) := by
  induction n using Int.induction_on with
  | zero => simp [fr_zero]
  | succ n ih =>
    rw [add_comm (n:ℤ), zpow_add₀ (NeZero.ne _), zpow_one, mul_smul, ih,
      p_theta, ← fr_add, mul_add, mul_one]
  | pred n ih =>
    apply smul_right_injective _ (NeZero.ne (p : ℚ_[p]))
    dsimp only
    rw [p_theta, ← fr_add, ← mul_smul, ← zpow_one (p : ℚ_[p])]
    simp only [← zpow_mul, one_mul]
    rw [← zpow_add₀ (NeZero.ne _), show 1 + (-(n:ℤ) - 1) = -n by omega, ih]
    ring_nf

lemma edge_term (i : ZMod h) (n : ℤ) (x : M.F) :
    edge M i ((p : M.L)^n * bump M x) =
      theta M h (fr p (-h*n + -i.val) x) := by
  rw [← p_act, map_smul, edge_theta, pztheta, ← fr_add]

/-- Filtration generated (topologically) by Teichmüller classes of bounded input size. -/
def U (M : Model p) (h : ℕ) (R : ℝ) : AddSubgroup (H M h) :=
  (AddSubgroup.closure (theta M h '' {x | ‖x‖ ≤ R})).topologicalClosure

def disk (V : Type*) [SeminormedAddCommGroup V] [IsUltrametricDist V] {r : ℝ} (hr : 0 ≤ r) :
    AddSubgroup V where
  carrier := {x | ‖x‖ ≤ r}
  zero_mem' := by simpa
  add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  neg_mem' := by simp

lemma closed_disk (V : Type*) [SeminormedAddCommGroup V] [IsUltrametricDist V]
    {r : ℝ} (hr : 0 ≤ r) : IsClosed (disk V hr : Set V) :=
  isClosed_le continuous_norm continuous_const

lemma generated_le {V : Type*} [TopologicalSpace V] [AddGroup V] [IsTopologicalAddGroup V]
    {s : Set V} {K : AddSubgroup V} (hK : IsClosed (K : Set V)) (hs : ∀ x ∈ s, x ∈ K) :
    (AddSubgroup.closure s).topologicalClosure ≤ K :=
  AddSubgroup.topologicalClosure_minimal _ ((K.closure_le).mpr fun _ => hs _) hK

open Filter Topology

variable {R S : ℝ}
section
omit [NeZero h]

lemma theta_mem {x : M.F} (hx : ‖x‖ ≤ R) : theta M h x ∈ U M h R :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)

lemma closed_U : IsClosed (U M h R : Set (H M h)) :=
  AddSubgroup.isClosed_topologicalClosure _

lemma U_le {K : AddSubgroup (H M h)} (hK : IsClosed (K : Set (H M h)))
    (gen : ∀ x : M.F, ‖x‖ ≤ R → theta M h x ∈ K) : U M h R ≤ K :=
  generated_le hK (by rintro _ ⟨x, hx, rfl⟩; exact gen x hx)

lemma U_mono (hRS : R ≤ S) : U M h R ≤ U M h S :=
  U_le closed_U fun _ hx => theta_mem (hx.trans hRS)
end

lemma norm_mem_U (hR : 0 ≤ R) {x : H M h} (hx : x ∈ U M h R) : ‖x‖ ≤ R ^ M.r := by
  refine U_le (closed_disk _ (Real.rpow_nonneg hR M.r)) ?_ hx
  intro y hy
  refine (edge_le ..).trans ?_
  rw [norm_bump]
  exact Real.rpow_le_rpow (norm_nonneg _) hy M.r_pos.le

lemma pz_mem (n : ℤ) {x : H M h} (hx : x ∈ U M h R) :
    ((p : ℚ_[p]) ^ n) • x ∈ U M h (shift p (-h*n) R) := by
  let sm := DistribSMul.toAddMonoidHom (H M h) ((p : ℚ_[p]) ^ n)
  change x ∈ AddSubgroup.comap sm (U M h (shift p (-h*n) R))
  refine U_le ?_ ?_ hx
  · exact closed_U.preimage (continuous_const.smul continuous_id')
  intro y hy
  change ((p : ℚ_[p]) ^ n) • theta M h y ∈ U M h _
  rw [pztheta]
  exact theta_mem (by rw [norm_fr]; exact shift_le _ _ (norm_nonneg _) hy)

lemma pz_mem_iff (n : ℤ) (hR : 0 ≤ R) {x : H M h} :
    ((p : ℚ_[p]) ^ n) • x ∈ U M h (shift p (-h*n) R) ↔ x ∈ U M h R :=
  ⟨fun hx => by
    simpa [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ (NeZero.ne _)), mul_neg,
      ← shift_add _ _ _ hR, shift_zero] using pz_mem (-n) hx, pz_mem n⟩

lemma p_mem {x : H M h} (hx : x ∈ U M h R) :
    (p : ℚ_[p]) • x ∈ U M h (shift p (-h) R) := by simpa using pz_mem 1 hx

lemma p_mem_iff (hR : 0 ≤ R) {x : H M h} :
    (p : ℚ_[p]) • x ∈ U M h (shift p (-h) R) ↔ x ∈ U M h R := by
  simpa using (pz_mem_iff (x := x) 1 hR)

lemma cast_le_p (n m : ℤ) (hc : 0 < n → n ≤ m) : (n : ℝ) ≤ (p : ℝ)^m := by
  rcases le_or_gt n 0 with hn|hn
  · exact (Int.cast_nonpos.mpr hn).trans (by positivity)
  refine le_trans ?_ (zpow_le_zpow_right₀ (prime_one_lt p).le (hc hn))
  lift n to ℕ using hn.le
  rw [zpow_natCast]
  exact_mod_cast (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt).le

lemma shift_rpow (p : ℕ) (i : ℤ) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    (shift p i r)^s = shift p i (r^s) := by
  rw [shift, shift, ← Real.rpow_mul hr, ← Real.rpow_mul hr, mul_comm]

lemma short_term (i : ZMod h) (n : ℤ) (x : M.F)
    (hx : ‖(p : M.L)^n * bump M x‖ ≤ 1) :
    edge M i ((p : M.L)^n * bump M x) ∈ U M h ((p : ℝ) ^ M.r⁻¹) := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans (prime_one_lt p)
  rw [← p_act, norm_smul, norm_zpow, Padic.norm_p, inv_zpow, norm_bump,
      inv_mul_le_iff₀ (by positivity), mul_one] at hx
  rw [edge_term]
  apply theta_mem
  rw [norm_fr, shift_le_iff _ (norm_nonneg _) (by positivity)]
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (shift_nonneg _ _ (by positivity)) M.r_pos).mp
  refine hx.trans ?_
  rw [shift_rpow _ _ (by positivity), Real.rpow_inv_rpow (by positivity) M.r_pos.ne',
    ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (prime_one_lt p).le
    (cast_le_p _ _ (by intros; nlinarith [NeZero.pos h]))

omit [NeZero h] in
lemma on_edge_generated (i : ZMod h) {s : Set M.L} {x : M.L}
    (hx : x ∈ (AddSubgroup.closure s).topologicalClosure)
    (gen : ∀ y ∈ s, edge M i y ∈ U M h R) : edge M i x ∈ U M h R :=
  generated_le (K := (U M h R).comap (edge M i).toAddMonoidHom)
    (closed_U.preimage (edge M i).continuous) gen hx

lemma short_mem {x : H M h} (hx : ‖x‖ < 1) :
    x ∈ U M h ((p : ℝ) ^ M.r⁻¹) := by
  obtain ⟨c, rfl, hc⟩ := lift_small hx
  rw [class_edges]
  refine AddSubgroup.sum_mem _ fun i _ => on_edge_generated i (M.approx (c i)) ?_
  rintro _ ⟨hs, n, a, rfl⟩
  exact short_term i n a (hs.trans ((norm_le_pi_norm c i).trans hc.le))

lemma small_mem (hR : 1 < R) :
    ∃ ε > 0, ∀ x : H M h, ‖x‖ < ε → x ∈ U M h R := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans (prime_one_lt p)
  let B := (p : ℝ) ^ M.r⁻¹
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨m, hm⟩ := eventually_atBot.1 ((tendsto_shift_bot p hB).eventually
    (ge_mem_nhds hR))
  let n := |m|
  have hn : shift p (-h*n) B ≤ R := hm _ (by
    dsimp [n]
    nlinarith [NeZero.pos h, neg_le_abs m, abs_nonneg m])
  have pn : (p : ℚ_[p]) ^ n ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  refine ⟨_, norm_pos_iff.mpr pn, fun x hx => U_mono hn ?_⟩
  rw [← smul_inv_smul₀ pn x]
  exact pz_mem n (short_mem (by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr pn), mul_one]
    exact hx))

lemma U_nhds (hR : 1 < R) : (U M h R : Set (H M h)) ∈ 𝓝 0 := by
  obtain ⟨ε, hε, sub⟩ := small_mem (M := M) (h := h) hR
  exact Metric.mem_nhds_iff.mpr ⟨ε, hε, fun x hx => sub x (mem_ball_zero_iff.mp hx)⟩

lemma absorb_U (hR : 1 < R) (x : H M h) :
    ∃ n : ℕ, ((p : ℚ_[p])^n) • x ∈ U M h R := by
  have lim : Tendsto (fun n : ℕ => ((p : ℚ_[p])^n) • x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (Padic.norm_p_lt_one (p := p))).smul_const x
  exact (lim.eventually (U_nhds hR)).exists

lemma escape_large (hR : 0 ≤ R) {x : H M h} (hx : x ≠ 0) :
    ∃ n : ℕ, (((p : ℚ_[p])^n)⁻¹) • x ∉ U M h R := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((R ^ M.r) / ‖x‖) (prime_one_lt p)
  refine ⟨n, fun he => ?_⟩
  have := norm_mem_U hR he
  rw [norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at this
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hn).not_ge this

lemma separate_U {x : H M h} (hx : x ≠ 0) : ∃ R > 1, x ∉ U M h R := by
  obtain ⟨n, hn⟩ := escape_large (R := 2) (by norm_num) hx
  refine ⟨_, shift_large p (-h*n) (show 1 < (2 : ℝ) by norm_num), fun he => ?_⟩
  apply hn
  apply (pz_mem_iff (n : ℤ) (by norm_num)).mp
  rwa [zpow_natCast, smul_inv_smul₀ (pow_ne_zero _ (NeZero.ne _))]

lemma strict_U (hR : 1 < R) {x : H M h} (hx : x ≠ 0) :
    ¬ U M h R ≤ U M h (shift p (-h) R) := by
  intro hle
  have h0 := zero_le_one.trans hR.le
  have all (y : H M h) : y ∈ U M h R := by
    obtain ⟨n, hn⟩ := absorb_U hR y
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ', mul_smul] at hn
      exact ih ((p_mem_iff h0).mp (hle hn))
  obtain ⟨n, hn⟩ := escape_large h0 hx
  exact hn (all _)

omit [NeZero h] in
lemma shrink_le (p : ℕ) [Fact p.Prime] (h : ℕ) (hR : 1 ≤ R) : shift p (-h) R ≤ R :=
  (shift_mono p hR (by omega : -(h:ℤ) ≤ 0)).trans_eq (shift_zero p _)

lemma theta_carry (hR : 1 ≤ R) {x y : M.F} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    theta M h x + theta M h y - theta M h (x+y) ∈ U M h (shift p (-h) R) := by
  rw [theta, theta, theta, ← map_add, ← map_sub]
  apply on_edge_generated 0 (M.carry x y)
  rintro _ ⟨n, c, hn, hc, rfl⟩
  rw [← bump_apply, edge_term, ZMod.val_zero, Nat.cast_zero, neg_zero, add_zero]
  apply theta_mem
  rw [norm_fr]
  exact (shift_le _ _ (norm_nonneg _) (hc.trans (max_le hx hy))).trans
    (shift_mono p hR (by nlinarith))

/-- Approximate image subgroup. -/
def approxRange {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    (K : AddSubgroup G) (S : AddSubgroup V) (f : G → V) (h0 : f 0 = 0)
    (hf : ∀ x ∈ K, ∀ y ∈ K, f x + f y - f (x+y) ∈ S) : AddSubgroup V where
  carrier := {z | ∃ x ∈ K, z - f x ∈ S}
  zero_mem' := ⟨0, K.zero_mem, by simp [h0]⟩
  add_mem' := by
    rintro z w ⟨x,hx,hz⟩ ⟨y,hy,hw⟩
    exact ⟨x+y, K.add_mem hx hy, by
      convert S.add_mem (S.add_mem hz hw) (hf x hx y hy) using 1; abel⟩
  neg_mem' := by
    rintro z ⟨x,hx,hz⟩
    refine ⟨-x, K.neg_mem hx, ?_⟩
    have e := hf x hx _ (K.neg_mem hx)
    rw [add_neg_cancel, h0] at e
    convert S.neg_mem (S.add_mem hz e) using 1
    abel

lemma represent (hR : 1 < R) {z : H M h} (hz : z ∈ U M h R) :
    ∃ x : M.F, ‖x‖ ≤ R ∧ z - theta M h x ∈ U M h (shift p (-h) R) := by
  let K := disk M.F (zero_le_one.trans hR.le)
  let S := U M h (shift p (-h) R)
  let V := approxRange K S _ theta_zero fun _ hx _ hy => theta_carry hR.le hx hy
  change z ∈ V
  refine U_le (V.isClosed_of_isOpen ?_) ?_ hz
  · apply V.isOpen_of_mem_nhds (g := 0)
    have sub : S ≤ V := fun y hy => ⟨0, K.zero_mem, by simpa⟩
    exact mem_of_superset (U_nhds (shift_large p _ hR)) sub
  · exact fun x hx => ⟨x, hx, by simp⟩

lemma theta_sub (hR : 1 ≤ R) {x y : M.F} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    theta M h x - theta M h y - theta M h (x-y) ∈ U M h (shift p (-h) R) := by
  have hs : ‖x-y‖ ≤ R := (disk M.F (zero_le_one.trans hR)).sub_mem hx hy
  have e := theta_carry (h := h) hR hs hy
  rw [sub_add_cancel] at e
  rw [sub_sub, add_comm, ← neg_sub]
  exact AddSubgroup.neg_mem _ e

lemma theta_sum (hR : 1 ≤ R) {ι : Type*} (a : ι → M.F) (ha : ∀ i, ‖a i‖ ≤ R)
    (s : Finset ι) :
    (∑ i ∈ s, theta M h (a i)) - theta M h (∑ i ∈ s, a i) ∈ U M h (shift p (-h) R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    have hs : ‖∑ j ∈ s, a j‖ ≤ R := (disk M.F (zero_le_one.trans hR)).sum_mem (fun j _ => ha j)
    rw [Finset.sum_insert his, Finset.sum_insert his]
    convert AddSubgroup.add_mem _ ih (theta_carry hR (ha i) hs) using 1
    abel

end OAI.NumberTheory.Transcendence.FF.Split
