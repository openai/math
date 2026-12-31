module

public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Profiles

A profile is a bounded measurable pointwise nonnegative real function on `TimeGroup G` with
compact support. We use actual functions; the `L¹` pseudometric helps to express invariance
under change on a null set. Intended here especially for compact Lie groups `G` with the Borel
sigma algebra.
-/

@[expose] public section
noncomputable section

open Set Function MeasureTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands
open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

variable (G) in
/-- Nonnegative profile or signal with compact support. -/
structure Profile where
  toFun : TimeGroup G → ℝ
  isSignal : IsSignal toFun
  nonneg : 0 ≤ toFun

namespace Profile
instance : CoeFun (Profile G) (fun _ ↦ TimeGroup G → ℝ) := ⟨toFun⟩

section Order

variable (f g : Profile G) (x : TimeGroup G)

theorem coe_injective : Function.Injective (toFun (G := G)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

@[ext] theorem ext {f g : Profile G} (h : ∀ x, f x = g x) : f = g := coe_injective (funext h)

@[simp] theorem coe_mk (f : TimeGroup G → ℝ) (hf hf') : (mk f hf hf' : TimeGroup G → ℝ) = f := rfl

theorem measurable : Measurable f := f.isSignal.measurable

theorem hasCompactSupport : HasCompactSupport f := f.isSignal.hasCompactSupport

theorem bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := f.isSignal.bdd

@[simp] theorem nonneg_apply : 0 ≤ f x := f.nonneg x

@[simp] theorem norm_apply : ‖f x‖ = f x := Real.norm_of_nonneg (f.nonneg x)

instance : Zero (Profile G) := ⟨⟨0, .zero, le_rfl⟩⟩
instance : Inhabited (Profile G) := ⟨0⟩

theorem coe_zero : (0 : Profile G).toFun = 0 := rfl
@[simp] theorem zero_apply : (0 : Profile G) x = 0 := rfl

instance : Max (Profile G) where
  max f g := ⟨_, f.isSignal.sup g.isSignal, f.nonneg.trans le_sup_left⟩

instance : Min (Profile G) where
  min f g := ⟨_, f.isSignal.inf g.isSignal, le_inf f.nonneg g.nonneg⟩

instance : LE (Profile G) := ⟨fun f g ↦ ∀ x, f x ≤ g x⟩
instance : LT (Profile G) := ⟨fun f g ↦ f ≤ g ∧ ¬ g ≤ f⟩

theorem le_def : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl
theorem coe_sup : (f ⊔ g).toFun = f.toFun ⊔ g.toFun := rfl
theorem coe_inf : (f ⊓ g).toFun = f.toFun ⊓ g.toFun := rfl
@[simp] theorem sup_apply : (f ⊔ g) x = f x ⊔ g x := rfl
@[simp] theorem inf_apply : (f ⊓ g) x = f x ⊓ g x := rfl

instance : DistribLattice (Profile G) :=
  fast_instance% Injective.distribLattice _ coe_injective .rfl .rfl coe_sup coe_inf

instance : OrderBot (Profile G) where
  bot := 0
  bot_le f := f.nonneg

instance : Add (Profile G) where
  add f g := ⟨_, f.isSignal.add g.isSignal, add_nonneg f.nonneg g.nonneg⟩

theorem coe_add : (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] theorem add_apply : (f + g) x = f x + g x := rfl

instance : SMul ℝ≥0 (Profile G) where
  smul c f := ⟨_, f.isSignal.const_smul (c : ℝ), fun x ↦ mul_nonneg c.2 (f.nonneg x)⟩

instance : SMul ℕ (Profile G) where
  smul n f :=
    ⟨n • f.toFun, by simpa only [Nat.cast_smul_eq_nsmul] using f.isSignal.const_smul (n : ℝ), nsmul_nonneg f.nonneg _⟩

theorem coe_smul (c : ℝ≥0) : (c • f).toFun = c • f.toFun := rfl
@[simp] theorem smul_apply (c : ℝ≥0) : (c • f) x = c * f x := rfl

theorem coe_nsmul (n : ℕ) : (n • f).toFun = n • f.toFun := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • f) x = n • f x := rfl

instance : AddCommMonoid (Profile G) :=
  fast_instance% Injective.addCommMonoid _ coe_injective coe_zero coe_add coe_nsmul

instance : IsOrderedCancelAddMonoid (Profile G) :=
  Injective.isOrderedCancelAddMonoid _ coe_add .rfl

/-- Coercion as an additive homomorphism. -/
def coeAddHom : Profile G →+ (TimeGroup G → ℝ) :=
  ⟨⟨toFun, coe_zero⟩, coe_add⟩

theorem coe_sum {ι : Type*} (s : Finset ι) (p : ι → Profile G) :
    (∑ i ∈ s, p i).toFun = ∑ i ∈ s, (p i).toFun :=
  map_sum coeAddHom _ _

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (p : ι → Profile G) :
    (∑ i ∈ s, p i) x = ∑ i ∈ s, p i x := by rw [coe_sum, Finset.sum_apply]

instance : Module ℝ≥0 (Profile G) :=
  fast_instance% Injective.module _ coeAddHom coe_injective fun _ _ ↦ rfl

instance : Sub (Profile G) where
  sub f g := ⟨_, (f.isSignal.sub g.isSignal).sup .zero, le_sup_right⟩

theorem coe_sub : (f - g).toFun = (f.toFun - g.toFun) ⊔ 0 := rfl
@[simp] theorem sub_apply : (f - g) x = (f x - g x) ⊔ 0 := rfl

theorem coe_sub_of_le {f g : Profile G} (h : g ≤ f) : (f - g).toFun = f.toFun - g.toFun :=
  sup_of_le_left (sub_nonneg.mpr h)

instance : CanonicallyOrderedAdd (Profile G) where
  exists_add_of_le {a b} h := ⟨b - a, coe_injective (by rw [coe_add, coe_sub_of_le h, add_sub_cancel])⟩
  le_add_self a b _ := le_add_of_nonneg_left (b.nonneg _)
  le_self_add a b _ := le_add_of_nonneg_right (b.nonneg _)

instance : OrderedSub (Profile G) where
  tsub_le_iff_right a b c := by
    change (∀ x, (a x - b x) ⊔ 0 ≤ c x) ↔ ∀ x, a x ≤ c x + b x
    simp only [sup_le_iff, nonneg_apply, and_true, sub_le_iff_le_add]

/-- Profile restricted to a measurable set. -/
def restrict (f : Profile G) {s : Set (TimeGroup G)} (hs : MeasurableSet s) : Profile G :=
  ⟨_, f.isSignal.indicator hs, Set.indicator_nonneg (fun _ _ ↦ f.nonneg _)⟩

@[simp] theorem coe_restrict {s : Set (TimeGroup G)} (hs : MeasurableSet s) :
    (f.restrict hs).toFun = s.indicator f := rfl

/-- Profile equal to age `c` on `s` and zero elsewhere. -/
def strip {s : Set (TimeGroup G)} (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (c : ℝ≥0) : Profile G :=
  ⟨_, .indicator_const ↑c hs hc, Set.indicator_nonneg (fun _ _ ↦ c.2)⟩

@[simp] theorem coe_strip {s : Set (TimeGroup G)} (hs : MeasurableSet s)
    (hc : IsCompact (closure s)) (c : ℝ≥0) :
    (strip hs hc c).toFun = s.indicator fun _ ↦ (c : ℝ) := rfl

end Order

section Time

variable [BorelSpace G]

/-- Multiply a profile by a time-exponential. -/
def weight (f : Profile G) (s : ℝ) : Profile G where
  toFun z := Real.exp (s * z.1.toAdd) * f z
  isSignal := f.isSignal.continuous_mul (by fun_prop)
  nonneg z := mul_nonneg (Real.exp_pos _).le (f.nonneg z)

@[simp] theorem weight_apply (f : Profile G) (s : ℝ) (z : TimeGroup G) :
    f.weight s z = Real.exp (s * z.1.toAdd) * f z := rfl

/-- The signal corresponding to a profile, weighted by `exp(x/2)`. -/
def signal (f : Profile G) : Profile G := f.weight (1/2)

/-- The profile corresponding to a signal, weighted by `exp(-x/2)`. -/
def profile (f : Profile G) : Profile G := f.weight (-1/2)

@[simp] theorem signal_apply (f : Profile G) (z : TimeGroup G) :
    f.signal z = Real.exp (z.1.toAdd / 2) * f z := by
  rw [signal, weight_apply, one_div_mul_eq_div]

@[simp] theorem profile_apply (f : Profile G) (z : TimeGroup G) :
    f.profile z = Real.exp (-z.1.toAdd / 2) * f z := by
  rw [profile, weight_apply, neg_div, neg_mul, one_div_mul_eq_div, neg_div]

end Time

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

section Shifts

/-- Left translation (pushforward by `(z * ·)`). -/
def left (f : Profile G) (z : TimeGroup G) : Profile G :=
  ⟨_, f.isSignal.comp_homeomorph (Homeomorph.mulLeft z⁻¹), fun _ ↦ f.nonneg_apply _⟩

/-- Right translation (pushforward by `(· * z)`). -/
def right (f : Profile G) (z : TimeGroup G) : Profile G :=
  ⟨_, f.isSignal.comp_homeomorph (Homeomorph.mulRight z⁻¹), fun _ ↦ f.nonneg_apply _⟩

/-- Profile under inversion. -/
def check (f : Profile G) : Profile G :=
  ⟨_, f.isSignal.comp_homeomorph (Homeomorph.inv _), fun _ ↦ f.nonneg_apply _⟩

variable (f : Profile G) (z x : TimeGroup G)
@[simp] theorem left_apply : f.left z x = f (z⁻¹ * x) := rfl
@[simp] theorem right_apply : f.right z x = f (x * z⁻¹) := rfl
@[simp] theorem check_apply : f.check x = f x⁻¹ := rfl

end Shifts

variable [CompactSpace G]

/-- Jordan representative condition (imposed on the actual representative). -/
def Jordan (f : Profile G) : Prop := ∀ᵐ z ∂kappa G, ContinuousAt f z

theorem integrable (f : Profile G) : Integrable f (kappa G) := f.isSignal.integrable

/-- Total mass. -/
def mass (f : Profile G) : ℝ := ∫ z, f z ∂kappa G

/-- Exponential moment. -/
def moment (f : Profile G) : ℝ := ∫ z, Real.exp z.1.toAdd * f z ∂kappa G

/-- Profile modulo a.e.-equality as an element of L¹. -/
def toL1 (f : Profile G) : TimeGroup G →₁[kappa G] ℝ := f.integrable.toL1 f

instance : PseudoMetricSpace (Profile G) :=
  .induced toL1 inferInstance

end Profile
end OAI.NumberTheory.Langlands
