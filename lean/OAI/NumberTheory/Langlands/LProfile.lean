module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuous profiles

For the volume calculation we use lower semicontinuous profiles allowing
unbounded support. Require boundedness and integrability both before and
after weighting by `exp(t)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
/-- Lower semicontinuous profile. -/
structure LProfile where
  toFun : TimeGroup G → ℝ
  nonneg (z) : 0 ≤ toFun z
  lower : LowerSemicontinuous toFun
  bounded : ∃ B : ℝ, ∀ z, toFun z ≤ B
  bounded_weight : ∃ B : ℝ, ∀ z, Real.exp z.1.toAdd * toFun z ≤ B
  integrable : Integrable toFun (kappa G)
  integrable_weight : Integrable (fun z => Real.exp z.1.toAdd * toFun z) (kappa G)

namespace LProfile

instance : CoeFun (LProfile G) (fun _ => TimeGroup G → ℝ) := ⟨toFun⟩

lemma coe_injective : Function.Injective (toFun (G := G)) := by
  rintro ⟨_⟩ ⟨_⟩ rfl; rfl

@[ext] lemma ext {P Q : LProfile G} (h : ∀ z, P z = Q z) : P = Q :=
  coe_injective <| funext h

lemma measurable (P : LProfile G) : Measurable P := P.lower.measurable

variable (P Q : LProfile G) (z x : TimeGroup G)

instance : Zero (LProfile G) :=
  ⟨⟨fun _ => 0, fun _ => le_rfl, continuous_const.lowerSemicontinuous,
    ⟨0,by simp⟩, ⟨0,by simp⟩, by simp, by simp⟩⟩

instance : Add (LProfile G) where
  add P Q := {
    toFun z := P z + Q z
    nonneg z := add_nonneg (P.nonneg z) (Q.nonneg z)
    lower := P.lower.add Q.lower
    bounded := by
      obtain ⟨A,h⟩ := P.bounded; obtain ⟨B,h'⟩ := Q.bounded
      exact ⟨A+B, fun z => add_le_add (h z) (h' z)⟩
    bounded_weight := by
      obtain ⟨A,h⟩ := P.bounded_weight; obtain ⟨B,h'⟩ := Q.bounded_weight
      exact ⟨A+B, fun z => by rw [mul_add]; exact add_le_add (h z) (h' z)⟩
    integrable := P.integrable.add Q.integrable
    integrable_weight := by
      simp_rw [mul_add]
      exact P.integrable_weight.add Q.integrable_weight }

lemma lower_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x)
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x => f x * g x) := by
  simp only [lowerSemicontinuous_iff, lowerSemicontinuousAt_iff] at *
  intro x b h
  by_cases h0 : b < 0
  · exact .of_forall fun y => h0.trans_le (mul_nonneg (f0 y) (g0 y))
  have gx := pos_of_mul_pos_right ((le_of_not_gt h0).trans_lt h) (f0 x)
  obtain ⟨a,h₁,h₂⟩ := exists_between ((div_lt_iff₀ gx).mpr h)
  have ha := (div_nonneg (le_of_not_gt h0) gx.le).trans_lt h₁
  filter_upwards [hf x a h₂, hg x (b / a)
    ((div_lt_iff₀' ha).mpr ((div_lt_iff₀ gx).mp h₁))] with y hy hy'
  exact ((div_lt_iff₀' ha).mp hy').trans_le
    (mul_le_mul_of_nonneg_right hy.le (g0 y))

instance : SMul ℝ≥0 (LProfile G) where
  smul r P := {
    toFun z := r * P z
    nonneg z := mul_nonneg r.2 (P.nonneg z)
    lower := lower_mul (fun _ => r.2) P.nonneg continuous_const.lowerSemicontinuous P.lower
    bounded := by
      obtain ⟨B,h⟩ := P.bounded
      exact ⟨r * B, fun z => mul_le_mul_of_nonneg_left (h z) r.2⟩
    bounded_weight := by
      obtain ⟨B,h⟩ := P.bounded_weight
      exact ⟨r * B, fun z => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h z) r.2⟩
    integrable := P.integrable.const_mul _
    integrable_weight := by
      convert P.integrable_weight.const_mul (r : ℝ) using 1
      ext; rw [mul_left_comm] }

instance : SMul ℕ (LProfile G) := ⟨fun n P => (n : ℝ≥0) • P⟩

instance : AddCommMonoid (LProfile G) :=
  fast_instance% coe_injective.addCommMonoid _ rfl (fun _ _ => rfl) fun R n => by
    ext z
    change ((n : ℝ≥0) : ℝ) * R z = n • R z
    simp

/-- Additive realization. -/
def toFunAdd : LProfile G →+ TimeGroup G → ℝ where
  toFun := toFun
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ≥0 (LProfile G) :=
  fast_instance% Function.Injective.module _ toFunAdd coe_injective fun _ _ => rfl

@[simp] lemma zero_apply : (0 : LProfile G) z = 0 := rfl

@[simp] lemma add_apply : (P + Q) z = P z + Q z := rfl

@[simp] lemma smul_apply (r : ℝ≥0) : (r • P) z = r * P z := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (F : ι → LProfile G) :
    (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z :=
  congrFun (map_sum toFunAdd F s) z |>.trans (Finset.sum_apply ..)

/-- Dominated construction. -/
def ofLE (f : TimeGroup G → ℝ) (nn : ∀ z, 0 ≤ f z) (lo : LowerSemicontinuous f)
    (le : ∀ z, f z ≤ P z) : LProfile G where
  toFun := f
  nonneg := nn
  lower := lo
  bounded := P.bounded.imp fun _ h z => (le z).trans (h z)
  bounded_weight := P.bounded_weight.imp fun _ h z =>
    (mul_le_mul_of_nonneg_left (le z) (Real.exp_pos _).le).trans (h z)
  integrable := P.integrable.mono_nonneg lo.measurable.aestronglyMeasurable (.of_forall nn)
    (.of_forall le)
  integrable_weight := by
    exact P.integrable_weight.mono_nonneg
      ((show Continuous (fun z : TimeGroup G => Real.exp z.1.toAdd) by fun_prop).measurable.mul
        lo.measurable).aestronglyMeasurable
      (.of_forall fun z => mul_nonneg (Real.exp_pos _).le (nn z))
      (.of_forall fun z => mul_le_mul_of_nonneg_left (le z) (Real.exp_pos _).le)

instance : LE (LProfile G) := ⟨fun P Q => P.toFun ≤ Q.toFun⟩
instance : LT (LProfile G) := ⟨fun P Q => P.toFun < Q.toFun⟩

instance : Max (LProfile G) where
  max P Q :=
    (P + Q).ofLE (fun z => max (P z) (Q z)) (fun z => le_max_of_le_left (P.nonneg z))
      (P.lower.sup Q.lower) fun z =>
        max_le (le_add_of_nonneg_right (Q.nonneg z)) (le_add_of_nonneg_left (P.nonneg z))

instance : Min (LProfile G) where
  min P Q := P.ofLE (fun z => min (P z) (Q z))
    (fun z => le_min (P.nonneg z) (Q.nonneg z)) (P.lower.inf Q.lower)
    fun _ => min_le_left ..

instance : DistribLattice (LProfile G) :=
  fast_instance% coe_injective.distribLattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def : P ≤ Q ↔ ∀ z, P z ≤ Q z := Iff.rfl

lemma zero_le : 0 ≤ P := P.nonneg

@[simp] lemma sup_apply : (P ⊔ Q) z = max (P z) (Q z) := rfl

@[simp] lemma inf_apply : (P ⊓ Q) z = min (P z) (Q z) := rfl

/-- Ordinary mass. -/
def mass : ℝ := ∫ z, P z ∂kappa G

/-- Weighted mass. -/
def moment : ℝ := ∫ z, Real.exp z.1.toAdd * P z ∂kappa G

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
lemma exp_right_inv :
    Real.exp x.1.toAdd =
      Real.exp z.1.toAdd * Real.exp ((x * z⁻¹).1.toAdd) := by
  rw [← Real.exp_add]
  simp

/-- Right translate. -/
def right : LProfile G where
  toFun x := P (x * z⁻¹)
  nonneg x := P.nonneg _
  lower := P.lower.comp (continuous_id.mul continuous_const)
  bounded := P.bounded.imp fun _ h _ => h _
  bounded_weight := by
    obtain ⟨B,h⟩ := P.bounded_weight
    refine ⟨Real.exp z.1.toAdd * B, fun x => ?_⟩
    rw [exp_right_inv z x, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le
  integrable := P.integrable.comp_mul_right _
  integrable_weight := by
    convert (P.integrable_weight.comp_mul_right z⁻¹).const_mul (Real.exp z.1.toAdd) using 1
    ext x
    rw [exp_right_inv z x, mul_assoc]

@[simp] lemma right_apply : P.right z x = P (x * z⁻¹) := rfl

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
lemma exp_inv_cancel (a : ℝ) :
    Real.exp x.1.toAdd * (Real.exp (x⁻¹.1.toAdd) * a) = a := by
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- Reversal (weighted). -/
def rev : LProfile G where
  toFun x := Real.exp (x⁻¹.1.toAdd) * P x⁻¹
  nonneg x := mul_nonneg (Real.exp_pos _).le (P.nonneg _)
  lower := (lower_mul (fun _ => (Real.exp_pos _).le) P.nonneg
    (show Continuous (fun y : TimeGroup G => Real.exp y.1.toAdd)
      by fun_prop).lowerSemicontinuous P.lower).comp continuous_inv
  bounded := P.bounded_weight.imp fun _ h _ => h _
  bounded_weight := by
    simp_rw [exp_inv_cancel]
    exact P.bounded.imp fun _ h _ => h _
  integrable := P.integrable_weight.comp_inv
  integrable_weight := by
    simp_rw [exp_inv_cancel]
    exact P.integrable.comp_inv

@[simp] lemma rev_apply : P.rev x = Real.exp (x⁻¹.1.toAdd) * P x⁻¹ := rfl

@[simp] lemma rev_rev : P.rev.rev = P := by
  ext x
  rw [rev_apply, rev_apply, exp_inv_cancel, inv_inv]

@[simp] lemma mass_rev : P.rev.mass = P.moment :=
  integral_inv_eq_self (fun x => Real.exp x.1.toAdd * P x) _

@[simp] lemma moment_rev : P.rev.moment = P.mass := by rw [← mass_rev, rev_rev]

@[simp] lemma mass_right : (P.right z).mass = P.mass :=
  integral_mul_right_eq_self P _

@[simp] lemma moment_right : (P.right z).moment = Real.exp z.1.toAdd * P.moment := by
  unfold moment
  rw [← integral_mul_right_eq_self (fun x => Real.exp x.1.toAdd * P x) z⁻¹,
    ← integral_const_mul]
  congr 1; ext x
  rw [exp_right_inv z x, mul_assoc, right_apply]

@[simp] lemma rev_zero : (0 : LProfile G).rev = 0 := by ext; simp

@[simp] lemma rev_add : (P + Q).rev = P.rev + Q.rev := by ext; simp [mul_add]

lemma rev_smul (r : ℝ≥0) : (r • P).rev = r • P.rev := by
  ext; simp [mul_left_comm]

@[simp] lemma mass_zero : (0 : LProfile G).mass = 0 := integral_zero _ _

@[simp] lemma mass_add : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

@[simp] lemma mass_smul (r : ℝ≥0) : (r • P).mass = r * P.mass :=
  integral_const_mul _ _

@[simp] lemma moment_zero : (0 : LProfile G).moment = 0 := by
  simp only [← mass_rev, rev_zero, mass_zero]

@[simp] lemma moment_add : (P + Q).moment = P.moment + Q.moment := by
  simp only [← mass_rev, rev_add, mass_add]

@[simp] lemma moment_smul (r : ℝ≥0) : (r • P).moment = r * P.moment := by
  simp only [← mass_rev, rev_smul, mass_smul]

@[simp] lemma mass_nonneg : 0 ≤ P.mass := integral_nonneg P.nonneg

@[simp] lemma moment_nonneg : 0 ≤ P.moment := by rw [← mass_rev]; exact mass_nonneg _

@[gcongr] lemma mass_mono {P Q : LProfile G} (h : P ≤ Q) : P.mass ≤ Q.mass :=
  integral_mono P.integrable Q.integrable h

@[gcongr] lemma rev_mono {P Q : LProfile G} (h : P ≤ Q) : P.rev ≤ Q.rev :=
  fun _ => mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

@[gcongr] lemma moment_mono {P Q : LProfile G} (h : P ≤ Q) : P.moment ≤ Q.moment := by
  simp only [← mass_rev]
  exact mass_mono (rev_mono h)

/-- Regard a compactly supported profile as an `LProfile`, provided lower
semicontinuous. -/
def ofProfile (p : Profile G) (h : LowerSemicontinuous p) : LProfile G where
  toFun := p
  nonneg := p.nonneg
  lower := h
  bounded := by simpa only [Profile.norm_apply] using p.bdd
  bounded_weight := by
    obtain ⟨B,hb⟩ := (p.weight 1).bdd
    simp only [Profile.norm_apply] at hb
    simp only [Profile.weight_apply, one_mul] at hb
    exact ⟨B,hb⟩
  integrable := p.integrable
  integrable_weight := by
    convert (p.weight 1).integrable using 1
    ext; simp

@[simp] lemma ofProfile_apply (p : Profile G) (h : LowerSemicontinuous p) :
    ofProfile p h z = p z := rfl

variable (t : ℝ)

open Set

/-- Compact truncation (restrict to open time interval `(-t,t)`). -/
def trunc : Profile G where
  toFun := {z | |z.1.toAdd| < t}.indicator P
  nonneg := indicator_nonneg fun z _ => P.nonneg z
  isSignal := by
    let s := {z : TimeGroup G | |z.1.toAdd| < t}
    have so : IsOpen s := isOpen_lt (by fun_prop) continuous_const
    refine {
      measurable := P.measurable.indicator so.measurableSet
      hasCompactSupport := ?_
      bdd := ?_
    }
    · let r := (Multiplicative.toAdd ⁻¹' Icc (-t) t) ×ˢ (univ : Set G)
      have rc : IsCompact r := IsCompact.prod
        (show IsCompact (Icc (-t) t) from isCompact_Icc) isCompact_univ
      have rcl : IsClosed r := IsClosed.prod
        (show IsClosed (Icc (-t) t) from isClosed_Icc) isClosed_univ
      have hi : Function.support (s.indicator P) ⊆ s :=
        fun _ h => by_contra fun he => h (indicator_of_notMem he _)
      exact rc.of_isClosed_subset isClosed_closure <| closure_minimal
        (hi.trans <| fun _ hz => ⟨abs_le.mp (le_of_lt hz), trivial⟩) rcl
    · obtain ⟨B,hb⟩ := P.bounded
      refine ⟨B, fun z => (norm_indicator_le_norm_self _ _).trans ?_⟩
      rw [Real.norm_of_nonneg (P.nonneg z)]
      exact hb z

lemma trunc_coe : (P.trunc t).toFun = {z | |z.1.toAdd| < t}.indicator P := rfl

lemma trunc_lower : LowerSemicontinuous (P.trunc t) := by
  let s := {z : TimeGroup G | |z.1.toAdd| < t}
  have so : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  have eqn : (P.trunc t).toFun = fun z => s.indicator (fun _ => (1 : ℝ)) z * P z := by
    ext z
    rw [trunc_coe]
    change s.indicator P z = _
    by_cases h : z ∈ s <;> simp [h]
  rw [eqn]
  exact lower_mul (indicator_nonneg fun _ _ => zero_le_one) P.nonneg
    (so.lowerSemicontinuous_indicator zero_le_one) P.lower

lemma trunc_mono : Monotone P.trunc :=
  fun _ _ h x => indicator_le_indicator_of_subset
    (fun _ hx => lt_of_lt_of_le hx h) P.nonneg x

lemma trunc_le : (P.trunc t).toFun ≤ P.toFun := by
  classical
  intro x
  rw [trunc_coe, indicator_apply]
  split
  · exact le_rfl
  · exact P.nonneg _

open Filter Topology

lemma eventually_trunc : ∀ᶠ T in atTop, P.trunc T z = P z :=
  (eventually_gt_atTop |z.1.toAdd|).mono fun _ h => by rw [trunc_coe, indicator_of_mem]; exact h

lemma tendsto_mass_trunc : Tendsto (fun T => (P.trunc T).mass) atTop (𝓝 P.mass) :=
  tendsto_integral_filter_of_dominated_convergence P
    (.of_forall fun T => (P.trunc T).measurable.aestronglyMeasurable)
    (.of_forall fun T => .of_forall fun x => by rw [Profile.norm_apply]; exact P.trunc_le T x)
    P.integrable
    (.of_forall fun x => tendsto_const_nhds.congr' ((P.eventually_trunc x).mono
      fun _ h => h.symm))

end LProfile
end OAI.NumberTheory.Langlands
