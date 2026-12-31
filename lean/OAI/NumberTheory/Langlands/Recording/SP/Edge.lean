module

public import OAI.NumberTheory.Langlands.Recording.SP.Packing
import OAI.NumberTheory.Langlands.Score.WidthBounds

/-!
# Edge matrices and width transfer
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP

open Probability.Langlands
open scoped BigOperators
universe u

variable {S : Type} [Fintype S] {A : Type} [Fintype A]

def rowSq (x : S → A → ℝ) (s : S) : ℝ := ∑ i, (x s i)^2
def vario (x : S → A → ℝ) (s t : S) : ℝ := ∑ i, (x s i - x t i)^2

/-- Quantitative variogram comparison at factor √16. -/
def Transfer (ε δ : ℝ) : Prop :=
  ∀ {S : Type} [Fintype S]
    {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] {X : S → C}
    {F : Score (Sb (bipro X))},
    (F.InRange (-1) 1) → ∀ {A : Type} [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]
    (x : S → A → ℝ) (y : S → B → ℝ),
    (∀ s, rowSq y s ≤ 1) →
    (∀ s t, vario x s t ≤ 16 * vario y s t) →
    ε ≤ F.raWidth x → δ ≤ F.raWidth y


open Finset Score

theorem transfer [HasRaCompare.{u}] {ε : ℝ} (h : 0 < ε) :
    ∃ δ > 0, Transfer.{u} ε δ := by
  obtain ⟨δ,hd,T⟩ := HasRaCompare.compare.{u} (1/4*ε) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro S _ C _ _ _ X F hf A _ _ B _ _ x y hy hv hx
  let z s i := 1/4 * x s i
  refine T F z y hf hy (fun s t => ?_) ?_
  · simp only [z, ← mul_sub,mul_pow, ← mul_sum]
    have v := hv s t; unfold vario at v
    linarith
  · have e b : raCharge z b = (1/4:ℝ) • raCharge x b := by
      funext s
      simp only [raCharge,z,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    apply (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
    simp only [raWidth,e,width_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/4), ← Finset.mul_expect]

variable {I : Type} [Fintype I] [DecidableEq I]

section
omit [Fintype S]

variable (p : S → Perm I)

/-- Selected edge matrix. -/
def edge (U : Finset I) (s : S) (a : I × I) : ℝ :=
  if a.1 ∈ U ∧ p s a.1 = a.2 then 1 / √(Fintype.card I : ℝ) else 0

def strand (b : I × I → Bool) (i : I) (s : S) : ℝ :=
  bipolar (b (i,p s i)) / √(Fintype.card I : ℝ)

theorem edge_charge (U : Finset I) (b : I × I → Bool) (s : S) :
    raCharge (edge p U) b s = ∑ i ∈ U, strand p b i s := by
  rw [raCharge,Fintype.sum_prod_type, ← sum_ite_mem_eq U]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ U
  · simp [edge,h,strand,div_eq_mul_inv]
  · simp [edge,h]

theorem edge_row [Nonempty I] (s : S) :
    rowSq (edge p univ) s = 1 := by
  have : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [rowSq,Fintype.sum_prod_type,edge,apply_ite (· ^ 2), inv_pow,Real.sq_sqrt this.le,this.ne']

def count (U : Finset I) (s t : S) : ℝ := #{i ∈ U | p s i ≠ p t i}

private theorem delta (k l : I) (x : ℝ) :
    ∑ j, ((if k=j then x else 0) - if l=j then x else 0)^2 =
      if k≠l then 2*x^2 else 0 := by
  by_cases h : k=l
  · simp [h]
  rw [ite_eq_left h,two_mul]
  calc
    _ = ∑ j : I, ((if k=j then x^2 else 0) + if l=j then x^2 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h' : k=j
      · subst j; simp [Ne.symm h]
      · by_cases h'' : l=j <;> simp [h',h'']
    _ = _ := by simp [sum_add_distrib]

theorem edge_vario (U : Finset I) (s t : S) :
    vario (edge p U) s t = count p U s t * (2 / (Fintype.card I : ℝ)) := by
  rw [vario,Fintype.sum_prod_type,count, ← sum_boole, sum_mul, ← sum_ite_mem_eq U]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ U
  · simp only [edge,h,true_and,ite_true,delta]
    split
    · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      ring
    · ring
  · simp [edge,h]

end

variable [Nonempty I] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}

theorem packed_width {ε δ} (T : Transfer.{u} ε δ)
    {p : S → Perm I} (hp : Packed p)
    (hf : F.InRange (-1) 1) {x : S → ℝ} (hx : ∀ s, |x s| ≤ 1)
    (hw : ε ≤ F.width x) :
    δ ≤ F.raWidth (edge p univ) := by
  let y (s : S) (_ : Unit) := x s
  refine T hf y _ (fun s => (edge_row ..).le) ?_ ?_
  · intro s t
    by_cases h : s=t
    · simp [vario,h]
    have c : (Fintype.card I : ℝ) ≤ 4 * count p univ s t := by
      unfold count
      exact_mod_cast hp h
    have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [edge_vario]
    simp only [vario,y,Fintype.sum_unique]
    have d : (x s - x t)^2 ≤ 4 := by
      nlinarith [abs_le.mp (hx s), abs_le.mp (hx t)]
    apply d.trans
    field_simp
    linarith only [c,pos]
  · have e b : raCharge y b = bipolar (b ()) • x := by funext s; simp [raCharge,y]
    simpa [raWidth,e,width_smul] using hw

end OAI.NumberTheory.Langlands.Recording.SP
