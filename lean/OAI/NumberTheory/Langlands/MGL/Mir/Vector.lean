module

public import OAI.NumberTheory.Langlands.MGL.Mir.Series
public import OAI.MeasureTheory.Langlands.IsPeriod.PeriodChain
import OAI.MeasureTheory.Langlands.PeriodFourier

/-!
# Periods on a column

The period measure is left arbitrary. Fourier uniqueness here relies on the
global-character separation theorem, passed in directly as `Separates`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.Mir

open MeasureTheory.Langlands
open _root_.MeasureTheory
open scoped Matrix ComplexConjugate

def Vec (k : ℕ) (F : Type) [Field F] [NumberField F] :=
  Multiplicative (Fin k → Adele F)

variable {F : Type} [Field F] [NumberField F] {n k : ℕ}

local notation "Ψ" => AddCharacter (Adele F)
local notation "Row" => Fin k → F

def Separates (ψ : Ψ) : Prop :=
  ∀ x, (∀ a : F, ψ (algebraMap F (Adele F) a * x) = 1) →
    ∃ b : F, algebraMap F (Adele F) b = x

namespace Vec

instance : CommGroup (Vec k F) := inferInstanceAs (CommGroup (Multiplicative (Fin k → Adele F)))
instance : TopologicalSpace (Vec k F) := inferInstanceAs (TopologicalSpace (Fin k → Adele F))
instance : MeasurableSpace (Vec k F) := _root_.borel _
instance : BorelSpace (Vec k F) := ⟨rfl⟩
instance : LocallyCompactSpace (Vec k F) := inferInstanceAs (LocallyCompactSpace (Fin k → Adele F))
instance : SecondCountableTopology (Vec k F) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Adele F))
instance : IsTopologicalGroup (Vec k F) :=
  inferInstanceAs (IsTopologicalGroup (Multiplicative (Fin k → Adele F)))
instance : T2Space (Vec k F) := inferInstanceAs (T2Space (Fin k → Adele F))

def val : Vec k F → Fin k → Adele F := id
def mk : (Fin k → Adele F) → Vec k F := id

@[simp] theorem val_one : (1 : Vec k F).val = 0 := rfl
@[simp] theorem val_mul (x y : Vec k F) : (x*y).val = x.val + y.val := rfl
@[simp] theorem val_inv (x : Vec k F) : x⁻¹.val = -x.val := rfl
@[simp] theorem val_mk (x : Fin k → Adele F) : (mk x).val = x := rfl
@[fun_prop] theorem continuous_val : Continuous (val (k := k) (F := F)) :=
  continuous_id (X := Vec k F)
@[fun_prop] theorem continuous_mk : Continuous (mk (k := k) (F := F)) :=
  continuous_id (X := Vec k F)
@[ext] theorem ext {x y : Vec k F} (h : x.val = y.val) : x = y := h

end Vec

@[simp] theorem vec_zero : vec (0 : Row) = 0 := by ext1; simp [vec]

theorem vec_add (a b : Row) : vec (a+b) = vec a + vec b := by ext1; simp [vec]
theorem vec_neg (a : Row) : vec (-a) = -vec a := by ext1; simp [vec]
theorem vec_single (i : Fin k) (a : F) : vec (Pi.single i a) = Pi.single i (algebraMap F _ a) := by
  funext j
  by_cases h : j = i <;> simp [vec, h]

def vecRat : Subgroup (Vec k F) where
  carrier := Set.range (fun a => Vec.mk (vec a))
  one_mem' := ⟨0, Vec.ext (by simp)⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,Vec.ext (by simp [vec_add])⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨-a,Vec.ext (by simp [vec_neg])⟩

def char (ψ : Ψ) (a : Row) (x : Vec k F) : ℂ := ψ (vec a ⬝ᵥ x.val)

section
variable (ψ : AddCharacter (Adele F)) (a b : Fin k → F) (x y : Vec k F)

@[fun_prop] theorem char_cont : Continuous (char ψ a) := by unfold char; fun_prop
@[simp] theorem char_zero : char ψ 0 x = 1 := by simp [char]
@[simp] theorem norm_char : ‖char ψ a x‖ = 1 := by simp [char]
@[simp] theorem char_ne_zero : char ψ a x ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem char_add : char ψ (a+b) x = char ψ a x * char ψ b x := by
  simp [char,vec_add,add_dotProduct]
theorem char_neg : char ψ (-a) x = (char ψ a x)⁻¹ := by
  simp [char,vec_neg]
theorem char_sub : char ψ (a-b) x = char ψ a x * (char ψ b x)⁻¹ := by
  rw [sub_eq_add_neg,char_add,char_neg]
theorem char_conj : conj (char ψ a x) = char ψ (-a) x := by
  rw [char_neg,char,← Circle.coe_inv_eq_conj, Circle.coe_inv]
theorem char_mul : char ψ a (x*y) = char ψ a x * char ψ a y := by
  simp [char,dotProduct_add]
theorem char_inv : char ψ a (x⁻¹) = (char ψ a x)⁻¹ := by simp [char]

end

variable {ψ : AddCharacter (Adele F)}

theorem char_periodic (hψ : ψ.IsGlobal) (a : Row) : LeftPeriodic vecRat (char ψ a) := by
  rintro _ ⟨b,rfl⟩ x
  rw [char_mul,char,Vec.val_mk,dot_vec,hψ.2,Circle.coe_one,one_mul]

theorem char_separates (hs : Separates ψ) (x : Vec k F)
    (hx : ∀ a, char ψ a x = 1) : x ∈ vecRat := by
  have h (i : Fin k) (u : F) : ψ (algebraMap F (Adele F) u * x.val i) = 1 := by
    apply Circle.ext
    simpa [char,vec_single] using hx (Pi.single i u)
  choose b hb using fun i => hs _ (h i)
  exact ⟨b,Vec.ext (funext hb)⟩

theorem char_nontrivial (hψ : ψ.IsGlobal) {a : Row} (ha : a ≠ 0) :
    ∃ x, char ψ a x ≠ 1 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext ha)
  by_contra! h
  apply hψ.1
  ext1 z
  let x : Vec k F := Vec.mk (Pi.single i (algebraMap F (Adele F) ((a i)⁻¹) * z))
  have e : vec a ⬝ᵥ x.val = z := by
    simp only [x,Vec.val_mk,dotProduct_single]
    change algebraMap F _ (a i) * _ = _
    rw [← mul_assoc, ← map_mul,mul_inv_cancel₀ hi,map_one,one_mul]
  rw [← e]
  exact Circle.ext (h x)

variable {μ : Measure (Vec k F)}

theorem int_char_zero (hψ : ψ.IsGlobal) (h : IsPeriod vecRat μ) {a : Row} (ha : a ≠ 0) :
    ∫ x, char ψ a x ∂μ = 0 := by
  obtain ⟨y,hy⟩ := char_nontrivial hψ ha
  have e := h.invariant (char_cont ψ a) (char_periodic hψ a) y
  simp only [char_mul,integral_mul_const] at e
  by_contra hz
  exact hy (mul_left_cancel₀ hz (e.trans (mul_one _).symm))

def coeff (μ : Measure (Vec k F)) (ψ : Ψ) (a : Row) (f : Vec k F → ℂ) : ℂ :=
  ∫ x, f x * (char ψ a x)⁻¹ ∂μ

def test (ψ : Ψ) (a : Row) (f : Vec k F → ℂ) (x : Vec k F) :=
  f x * (char ψ a x)⁻¹

theorem test_cont {f : Vec k F → ℂ} (hf : Continuous f) (ψ : Ψ) (a : Row) :
    Continuous (test ψ a f) :=
  hf.mul ((char_cont ψ a).inv₀ (char_ne_zero ψ a))

theorem test_periodic {f : Vec k F → ℂ} (hψ : ψ.IsGlobal) (hp : LeftPeriodic vecRat f)
    (a : Row) : LeftPeriodic vecRat (test ψ a f) := by
  intro γ hγ x
  rw [test,test,hp γ hγ,char_periodic hψ a γ hγ]

theorem coeff_unique (hψ : ψ.IsGlobal) (hs : Separates ψ) (h : IsPeriod vecRat μ)
    {f g : Vec k F → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf' : LeftPeriodic vecRat f) (hg' : LeftPeriodic vecRat g)
    (he : ∀ a, coeff μ ψ a f = coeff μ ψ a g) :
    ∀ x, f x = g x := by
  suffices ∀ x, f x - g x = 0 from fun x => sub_eq_zero.mp (this x)
  apply h.fourier_zero (char ψ) (char_cont ψ) (char_periodic hψ)
    ⟨0,char_zero ψ⟩ (fun a b => ⟨a+b,char_add ψ a b⟩)
    (fun a => ⟨-a,fun x => (char_conj ..).symm⟩) _ (hf.sub hg)
  · intro γ hγ x; simp only [Pi.sub_apply]; rw [hf' γ hγ,hg' γ hγ]
  · intro a
    have h1 := h.integrable (test_cont hf ψ (-a)) (test_periodic hψ hf' _)
    have h2 := h.integrable (test_cont hg ψ (-a)) (test_periodic hψ hg' _)
    have hz := (integral_sub h1 h2).trans (sub_eq_zero.mpr (he (-a)))
    simpa only [test,char_neg,inv_inv,Pi.sub_apply,sub_mul] using hz
  · intro x y e
    apply char_separates hs
    intro a
    rw [char_mul,e,char_inv,mul_inv_cancel₀ (char_ne_zero _ _ _)]

open scoped Classical in
theorem coeff_series (hψ : ψ.IsGlobal) (h : IsPeriod vecRat μ)
    {ι : Type*} [Countable ι] (row : ι → (Row)) {c : ι → ℂ} (hc : Summable c) (a : Row) :
    coeff μ ψ a (fun x => ∑' i, char ψ (row i) x * c i) =
      ∑' i, if row i = a then c i else 0 := by
  have := h.prob
  let term i x := char ψ (row i - a) x * c i
  have eq (i) (x : Vec k F) :
      char ψ (row i) x * c i * (char ψ a x)⁻¹ = term i x := by
    unfold term; rw [char_sub,mul_right_comm]
  have hi i : Integrable (term i) μ :=
    (h.integrable (char_cont ψ _) (char_periodic hψ _)).mul_const _
  have hs : Summable (fun i => ∫ x, ‖term i x‖ ∂μ) := by
    simpa [term] using hc.norm
  simp only [coeff, ← tsum_mul_right (a := (char ψ a _)⁻¹), eq]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  refine tsum_congr fun i => ?_
  rw [show term i = fun x => char ψ (row i - a) x * c i from rfl, integral_mul_const]
  split
  · rename_i e; simp [e]
  · rename_i e; rw [int_char_zero hψ h (sub_ne_zero.mpr e),zero_mul]

end OAI.NumberTheory.Langlands.MGL.Mir
