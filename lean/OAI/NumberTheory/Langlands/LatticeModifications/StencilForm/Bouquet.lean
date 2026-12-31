module

public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Extending a value formula from high widths -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

open MvPolynomial Lab Filter

variable {σ V : Type} [AddCommGroup V] [Module ℝ V]
  {n : ℕ} (j : StencilForm n V)
  (d : V) (L : (σ → ℝ) →ₗ[ℝ] V)

private theorem poly [Fintype σ] (k : ℕ) (ls : List V) :
    ∃ p : MvPolynomial σ ℂ, ∀ x,
      eval (rc x) p = j.table (List.replicate k (d + L x) ++ ls) := by
  induction k generalizing ls with
  | zero => exact ⟨C (j.table ls), by simp⟩
  | succ k ih =>
    classical
    choose p hp using ih
    let e (i : σ) : σ → ℝ := Pi.single i (1 : ℝ)
    refine ⟨p (d :: ls) + ∑ i, X i * p (L (e i) :: ls), fun x => ?_⟩
    have h (y : V) : eval (rc x) (p (y :: ls)) =
        j.consLinear (List.replicate k (d + L x) ++ ls) y := by
      rw [hp,j.move]
      rfl
    rw [List.replicate_succ,List.cons_append]
    change _ = (j.consLinear (List.replicate k (d + L x) ++ ls) (d + L x) : ℂ)
    have sum : L x = ∑ i, x i • L (e i) := by
      simp_rw [← map_smul,← map_sum]
      congr 1
      ext i
      simp [e,Finset.sum_apply,Pi.single_apply]
    simp_rw [map_add,map_sum,map_mul,h]
    rw [sum]
    simp


/-- From a high-width identity on rational widths to all widths. -/
theorem vol_extension [Finite σ] (g : ℂ) (p : MvPolynomial σ ℂ)
    (h : ∀ᶠ v : σ → ℚ in atTop, eval (rc (qr v)) p = g * j.vol (d + L (qr v))) (x : σ → ℝ) :
    eval (rc x) p = g * j.vol (d + L x) := by
  let := Fintype.ofFinite σ
  obtain ⟨a,ha⟩ := poly j d L n []
  let b := C g * (a * C (n.factorial:ℂ)⁻¹)
  have r (x : σ → ℝ) : eval (rc x) b = g * j.vol (d + L x) := by
    simp [b,ha,vol,div_eq_mul_inv]
  suffices p = b by rw [this,r]
  obtain ⟨v,hv⟩ := eventually_atTop.1 h
  apply MvPolynomial.funext_set (fun i => ((↑) : ℚ → ℂ) '' Set.Ici (v i))
    (fun i => (Set.Ici_infinite _).image (Rat.cast_injective (α := ℂ)).injOn)
  intro z hz
  choose q hq he using fun i => hz i (Set.mem_univ i)
  have eq : z = rc (qr q) := by funext i; rw [← he i]; simp
  rw [eq,r,hv q hq]

end OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

