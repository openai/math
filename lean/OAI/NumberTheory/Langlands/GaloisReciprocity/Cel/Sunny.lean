module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cross
import OAI.Analysis.Langlands.SignalDensity

/-!
# Nonnegative scores and energy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}

section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {R : X → X → Prop}

/-- Unpack to real part. -/
def pale : Reading R →ₗ[ℝ] X → ℝ where
  toFun f x := (f x).re
  map_add' _ _ := rfl
  map_smul' _ _ := by funext; simp

lemma pale_apply (f : Reading R) (x : X) : pale f x = (f x).re := rfl

lemma pale_signal (f : Reading R) : IsSignal (pale f) :=
  f.signal.map Complex.continuous_re rfl

def Sunny (f : Reading R) : Prop := ∀ x, 0 ≤ f x

namespace Sunny

variable {f g : Reading R}

lemma zero : Sunny (0 : Reading R) := fun _ => le_rfl

lemma add (hf : Sunny f) (hg : Sunny g) : Sunny (f+g) :=
  fun x => add_nonneg (hf x) (hg x)

lemma smul (hf : Sunny f) {c : ℝ} (hc : 0 ≤ c) : Sunny (c • f) :=
  fun x => smul_nonneg hc (hf x)

lemma sum {ι : Type*} {t : Finset ι} {f : ι → Reading R} (h : ∀ i ∈ t, Sunny (f i)) :
    Sunny (∑ i ∈ t, f i) := by
  intro x
  rw [coe_sum, Finset.sum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi x

lemma pos (hf : Sunny f) : 0 ≤ pale f := fun x => (hf x).1

lemma lift (hf : Sunny f) (x) : (pale f x : ℂ) = f x :=
  Complex.ext rfl (hf x).2

lemma conj_val (hf : Sunny f) (x) : conj (f x) = f x := by rw [←hf.lift, Complex.conj_ofReal]

lemma fixed (hf : Sunny f) : star f = f :=
  Reading.ext _ _ hf.conj_val

lemma norm_val (hf : Sunny f) (x) : ‖f x‖ = pale f x := by
  rw [←hf.lift, Complex.norm_of_nonneg (hf.pos x)]

variable [Group X] [Mill R] [BorelSpace X] [IsTopologicalGroup X] [SecondCountableTopology X]

lemma mul (hf : Sunny f) (hg : Sunny g) : Sunny (f*g) := by
  intro x
  rw [Reading.coe_mul, mulConv_apply]
  exact integral_nonneg fun y => mul_nonneg (hf y) (hg _)

lemma pale_mul (hf : Sunny f) (hg : Sunny g) :
    pale (f*g) = mulConv (Mill.μ R) (pale f) (pale g) := by
  funext x
  apply Complex.ofReal_injective
  rw [(hf.mul hg).lift, Reading.coe_mul, mulConv_apply, mulConv_apply, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, hf.lift, hg.lift]

lemma mean_pos (hf : Sunny f) : 0 ≤ mean f :=
  integral_nonneg hf

end Sunny
end

lemma pale_reads (F : Score L) : Reads L.label (pale F) :=
  fun _ _ _ h => congrArg Complex.re <| F.same ⟨rfl, congrArg Subtype.val h⟩

def rich (f : TimeGroup L.G → ℝ) (hf : IsSignal f) (hr : Reads L.label f) : Score L :=
  Reading.mk (fun x => f x) (hf.map Complex.continuous_ofReal rfl) (by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨rfl : x=y,h⟩
    exact congrArg Complex.ofReal (hr x a b (Subtype.ext h)))

lemma sunny_rich {f : TimeGroup L.G → ℝ} (hf hr) (h : 0 ≤ f) : Sunny (rich f hf hr) :=
  fun x => ⟨h x,rfl⟩

lemma Sunny.shift {F : Score L} (h : Sunny F) (t) : Sunny (shift t F) :=
  fun _ => h _

def ink (F : Score L) : ℝ := ∫ z, ‖F z‖ ∂kappa L.G

lemma ink_nonneg (F : Score L) : 0 ≤ ink F := integral_nonneg fun _ => norm_nonneg _

lemma Sunny.ink_eq {F : Score L} (h : Sunny F) : ink F = ∫ z, pale F z ∂kappa L.G := by
  simp only [ink, h.norm_val]

lemma Sunny.mean_eq {F : Score L} (h : Sunny F) : mean F = ↑(ink F) := by
  rw [h.ink_eq, ← integral_complex_ofReal]
  simp only [h.lift]
  rfl

lemma Sunny.ink_mul {F G : Score L} (h : Sunny F) (k : Sunny G) :
    ink (F*G) = ink F * ink G := by
  apply Complex.ofReal_injective
  rw [← (h.mul k).mean_eq, mean_mul, h.mean_eq, k.mean_eq, Complex.ofReal_mul]

namespace Oxide

variable (s : Oxide L) {F G : Score L}

def price (F : Score L) : ℝ≥0∞ := s.E (pale F)

@[simp] lemma price_zero : s.price 0 = 0 := by rw [price, map_zero, s.laws.zero]

lemma price_smul (hf : Sunny F) {c : ℝ} (hc : 0 ≤ c) :
    s.price (c • F) = ENNReal.ofReal c ^ 2 * s.price F := by
  rw [price, map_smul, ← NNReal.coe_mk c hc, ENNReal.ofReal_coe_nnreal]
  exact s.laws.smul (pale_signal _) hf.pos _

lemma price_shift (hf : Sunny F) (t) : s.price (shift t F) = s.price F :=
  s.laws.mul_left (pale_signal _) hf.pos _

lemma price_mul (hf : Sunny F) (hf' : s.price F ≠ ∞)
    (hg : Sunny G) (hg' : s.price G ≠ ∞) : s.price (F*G) ≤ s.price F * s.price G := by
  rw [price, hf.pale_mul hg]
  exact s.laws.conv (pale_signal _) hf.pos hf' (pale_signal _) hg.pos hg'

lemma price_pair {U : Score L} (hu : Sunny U)
    (hf : Sunny F) (hf' : s.price F ≠ ∞) (hg : Sunny G) (hg' : s.price G ≠ ∞) :
    s.price (U*(F*G)) ≠ ∞ := by
  have hp := s.laws.measure_conv (pale_signal _) hf.pos hf' (pale_signal _) hg.pos hg'
    (densityMeasure (kappa L.G) (pale U))
    (densityMeasure_finite (pale_signal _).integrable hu.pos) (pale_signal _).densityMeasure_compact
  rw [measConv_densityMeasure (pale_signal _).measurable hu.pos,
    densityMeasure_univ (pale_signal _).integrable hu.pos] at hp
  rw [price, hu.pale_mul (hf.mul hg), hf.pale_mul hg]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hf') hg') hp

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
