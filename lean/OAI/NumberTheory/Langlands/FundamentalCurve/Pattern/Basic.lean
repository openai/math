module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Patterns

Upper semicontinuous order prescriptions, including a *designated* support, as in
Definition `fc:gates:pattern` in Paper 2. We also use them as unary patterns
(Definition `fc:topos:unarypattern`). We keep the designation even after
multiplication by zero. Thus `0` means the *empty* pattern, not the typical
"order zero" prescription.

We say that a larger pattern dominates a smaller one with `Margin` if it is
strictly larger in height on the smaller one's entire designated support.
A sufficiently regular pattern dominating in this sense is an *envelope*.
We do not use the term to refer to plain pointwise domination.
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Pattern: an upper semicontinuous height on a designated compact support. -/
@[ext]
structure Pattern (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  height : X → ℝ
  isCompact : IsCompact carrier
  nonneg : ∀ x, 0 ≤ height x
  upper : UpperSemicontinuous height
  support_subset : Function.support height ⊆ carrier

namespace Pattern

variable {X : Type*} [TopologicalSpace X]

instance : CoeFun (Pattern X) (fun _ ↦ X → ℝ) := ⟨height⟩

theorem ext' {a b : Pattern X} (hs : a.carrier = b.carrier) (h : ∀ x, a x = b x) :
    a = b :=
  Pattern.ext hs (funext h)

theorem mem_carrier {a : Pattern X} {x : X} (h : 0 < a x) : x ∈ a.carrier :=
  a.support_subset h.ne'

theorem of_notMem {a : Pattern X} {x : X} (h : x ∉ a.carrier) : a x = 0 :=
  not_ne_iff.mp (fun hn ↦ h (a.support_subset hn))

theorem tsupport_subset [T2Space X] (a : Pattern X) : tsupport a ⊆ a.carrier :=
  closure_minimal a.support_subset a.isCompact.isClosed

/-! ## Order -/

instance : PartialOrder (Pattern X) where
  le a b := a.carrier ⊆ b.carrier ∧ ∀ x, a x ≤ b x
  le_refl a := ⟨subset_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun x ↦ (h.2 x).trans (k.2 x)⟩
  le_antisymm _ _ h k := ext' (h.1.antisymm k.1) (fun x ↦ (h.2 x).antisymm (k.2 x))

theorem le_iff {a b : Pattern X} :
    a ≤ b ↔ a.carrier ⊆ b.carrier ∧ ∀ x, a x ≤ b x := Iff.rfl

/-- Pointwise domination with a strict margin on the smaller designated support. -/
def Margin (a b : Pattern X) : Prop :=
  ∀ x ∈ a.carrier, a x < b x

namespace Margin

variable {a b c : Pattern X}

theorem pos (h : a.Margin b) {x : X} (hx : x ∈ a.carrier) : 0 < b x :=
  (a.nonneg x).trans_lt (h x hx)

theorem le (h : a.Margin b) : a ≤ b := by
  refine ⟨fun _ hx ↦ mem_carrier (h.pos hx), fun x ↦ ?_⟩
  by_cases hx : x ∈ a.carrier
  · exact (h x hx).le
  · rw [of_notMem hx]
    exact b.nonneg _

theorem of_le (h : b.Margin c) (k : a ≤ b) : a.Margin c :=
  fun x hx ↦ (k.2 x).trans_lt (h x (k.1 hx))

theorem trans_le (h : a.Margin b) (k : b ≤ c) : a.Margin c :=
  fun x hx ↦ (h x hx).trans_le (k.2 x)

theorem trans (h : a.Margin b) (k : b.Margin c) : a.Margin c :=
  h.trans_le k.le

end Margin

/-! ## Constant patterns -/

/-- Height zero on a designated compact. -/
def base (S : Set X) (hS : IsCompact S) : Pattern X where
  carrier := S
  height _ := 0
  isCompact := hS
  nonneg _ := le_rfl
  upper := continuous_const.upperSemicontinuous
  support_subset _ h := (h rfl).elim

@[simp] theorem carrier_base (S : Set X) (hS : IsCompact S) : (base S hS).carrier = S := rfl

@[simp] theorem base_apply (S : Set X) (hS : IsCompact S) (x : X) : base S hS x = 0 := rfl

instance : Zero (Pattern X) := ⟨base ∅ isCompact_empty⟩

@[simp] theorem carrier_zero : (0 : Pattern X).carrier = ∅ := rfl

@[simp] theorem zero_apply (x : X) : (0 : Pattern X) x = 0 := rfl

@[simp] theorem zero_margin (a : Pattern X) : (0 : Pattern X).Margin a :=
  fun _ h ↦ h.elim

theorem zero_le (a : Pattern X) : 0 ≤ a := (zero_margin _).le

@[simp] theorem carrier_eq_empty {a : Pattern X} : a.carrier = ∅ ↔ a = 0 := by
  constructor
  · intro h
    refine ext' h (fun x ↦ of_notMem ?_)
    simp [h]
  · rintro rfl; rfl

@[simp] theorem carrier_nonempty {a : Pattern X} : a.carrier.Nonempty ↔ a ≠ 0 := by
  rw [nonempty_iff_ne_empty, Ne, carrier_eq_empty]

section T2

variable [T2Space X]

/-- Constant height on a compact (zero outside). -/
def const (S : Set X) (hS : IsCompact S) (r : ℝ≥0) : Pattern X where
  carrier := S
  height := S.indicator fun _ ↦ (r : ℝ)
  isCompact := hS
  nonneg x := by by_cases hx : x ∈ S <;> simp [hx]
  upper := hS.isClosed.upperSemicontinuous_indicator r.coe_nonneg
  support_subset := support_indicator_subset

@[simp] theorem carrier_const (S : Set X) (hS : IsCompact S) (r : ℝ≥0) :
    (const S hS r).carrier = S := rfl

theorem const_apply (S : Set X) (hS : IsCompact S) (r : ℝ≥0) (x : X) :
    const S hS r x = S.indicator (fun _ ↦ (r : ℝ)) x := rfl

@[simp] theorem const_zero (S : Set X) (hS : IsCompact S) : const S hS 0 = base S hS := by
  refine ext' rfl ?_
  intro x
  by_cases hx : x ∈ S <;> simp [const_apply, hx]

/-- Pattern supported on a singleton. -/
def single (x : X) (r : ℝ≥0) : Pattern X :=
  const {x} isCompact_singleton r

@[simp] theorem carrier_single (x : X) (r : ℝ≥0) : (single x r).carrier = {x} := rfl

@[simp] theorem single_apply (x : X) (r : ℝ≥0) : single x r x = r := by
  simp [single, const_apply]

theorem single_zero (x : X) : single x 0 = base {x} isCompact_singleton :=
  const_zero _ _

end T2

/-! ## Addition -/

instance : Add (Pattern X) where
  add a b :=
    { carrier := a.carrier ∪ b.carrier
      height := fun x ↦ a x + b x
      isCompact := a.isCompact.union b.isCompact
      nonneg := fun x ↦ add_nonneg (a.nonneg x) (b.nonneg x)
      upper := a.upper.add b.upper
      support_subset := (Function.support_add a b).trans
        (union_subset_union a.support_subset b.support_subset) }

@[simp] theorem carrier_add (a b : Pattern X) : (a + b).carrier = a.carrier ∪ b.carrier := rfl

@[simp] theorem add_apply (a b : Pattern X) (x : X) : (a + b) x = a x + b x := rfl

instance : AddCommMonoid (Pattern X) where
  add_assoc _ _ _ := ext' (union_assoc ..) fun _ ↦ add_assoc ..
  zero_add _ := ext' (empty_union _) fun _ ↦ zero_add _
  add_zero _ := ext' (union_empty _) fun _ ↦ add_zero _
  add_comm _ _ := ext' (union_comm ..) fun _ ↦ add_comm ..
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Pattern X) where
  add_le_add_left _ _ h _ :=
    ⟨union_subset_union h.1 subset_rfl, fun x ↦ add_le_add (h.2 x) le_rfl⟩

theorem Margin.add {a b c d : Pattern X} (h : a.Margin c) (k : b.Margin d) :
    (a + b).Margin (c + d) := by
  intro x hx
  rcases hx with hxa | hxb
  · exact add_lt_add_of_lt_of_le (h _ hxa) (k.le.2 _)
  · exact add_lt_add_of_le_of_lt (h.le.2 _) (k _ hxb)

/-! ## Scalar multiplication by nonnegative reals (no zero action!) -/

instance : SMul ℝ≥0 (Pattern X) where
  smul r a :=
    { carrier := a.carrier
      height := fun x ↦ r * a x
      isCompact := a.isCompact
      nonneg := fun x ↦ mul_nonneg r.coe_nonneg (a.nonneg x)
      upper := (continuous_const.mul continuous_id).comp_upperSemicontinuous a.upper
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h r.coe_nonneg)
      support_subset := fun _ h ↦ a.support_subset (right_ne_zero_of_mul h) }

@[simp] theorem carrier_smul (r : ℝ≥0) (a : Pattern X) : (r • a).carrier = a.carrier := rfl

@[simp] theorem smul_apply (r : ℝ≥0) (a : Pattern X) (x : X) : (r • a) x = r * a x := rfl

instance : DistribMulAction ℝ≥0 (Pattern X) where
  one_smul _ := ext' rfl fun _ ↦ one_mul _
  mul_smul _ _ _ := ext' rfl fun _ ↦ mul_assoc ..
  smul_zero _ := ext' rfl fun _ ↦ mul_zero _
  smul_add _ _ _ := ext' rfl fun _ ↦ mul_add ..

theorem zero_smul (a : Pattern X) : (0 : ℝ≥0) • a = base a.carrier a.isCompact :=
  ext' rfl fun _ ↦ zero_mul _

theorem add_smul (r s : ℝ≥0) (a : Pattern X) : (r + s) • a = r • a + s • a :=
  ext' (union_self _).symm fun _ ↦ add_mul ..

theorem smul_mono {r s : ℝ≥0} {a b : Pattern X} (hrs : r ≤ s) (h : a ≤ b) :
    r • a ≤ s • b :=
  ⟨h.1, fun x ↦ mul_le_mul hrs (h.2 x) (a.nonneg x) s.coe_nonneg⟩

theorem Margin.smul {a b : Pattern X} (h : a.Margin b) {r : ℝ≥0} (hr : 0 < r) :
    (r • a).Margin (r • b) :=
  fun x hx ↦ mul_lt_mul_of_pos_left (h x hx) hr

theorem smul_base (r : ℝ≥0) (S : Set X) (hS : IsCompact S) :
    r • base S hS = base S hS :=
  ext' rfl fun _ ↦ mul_zero _

/-- Pattern with continuous height and no excess designation. -/
structure IsCutoff (a : Pattern X) : Prop where
  continuous : Continuous a
  tsupport_eq : tsupport a = a.carrier

/-- A pattern with compact support from a nonnegative continuous function. -/
def cutoff (f : X → ℝ) (h : Continuous f) (h₀ : ∀ x, 0 ≤ f x) (hs : HasCompactSupport f) :
    Pattern X where
  carrier := tsupport f
  height := f
  isCompact := hs
  nonneg := h₀
  upper := h.upperSemicontinuous
  support_subset := subset_closure

theorem isCutoff_cutoff (f : X → ℝ) (h : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    (hs : HasCompactSupport f) : (cutoff f h h₀ hs).IsCutoff :=
  ⟨h, rfl⟩

end Pattern
end OAI.NumberTheory.Langlands.FundamentalCurve
