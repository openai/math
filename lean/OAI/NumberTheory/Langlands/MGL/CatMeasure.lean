module

public import OAI.NumberTheory.Langlands.MGL.Cat
public import OAI.MeasureTheory.Langlands.MatMeasure

/-! # Topological and measure properties of concatenation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

open _root_.MeasureTheory Matrix

variable {a b n : ℕ} (h : a + b = n)
variable {ι R : Type}

section Topology
variable [TopologicalSpace R]

variable (R) in
def catHomeo : ((Fin a → R) × (Fin b → R)) ≃ₜ (Fin n → R) where
  toFun p := cat h p.1 p.2
  invFun f := (f ∘ catL h, f ∘ catR h)
  left_inv p := Prod.ext (funext fun _ => cat_left ..) (funext fun _ => cat_right ..)
  right_inv f := cat_restrict h _
  continuous_toFun := by
    refine continuous_pi ?_
    intro i
    induction i using cat_cases h <;> simp only [cat_left, cat_right] <;> fun_prop
  continuous_invFun := by
    simp only [Function.comp_def]
    fun_prop


variable (ι R) in
def vcatHomeo : Matrix (Fin a) ι R × Matrix (Fin b) ι R ≃ₜ Matrix (Fin n) ι R :=
  catHomeo h (ι → R)

def matTransposeHomeo {κ : Type} : Matrix ι κ R ≃ₜ Matrix κ ι R where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose

variable (ι R) in
def hcatHomeo : Matrix ι (Fin a) R × Matrix ι (Fin b) R ≃ₜ Matrix ι (Fin n) R :=
  (Homeomorph.prodCongr matTransposeHomeo matTransposeHomeo).trans
    ((vcatHomeo h ι R).trans matTransposeHomeo)

@[simp] theorem catHomeo_apply (p) : catHomeo h R p = cat h p.1 p.2 := rfl
@[simp] theorem vcatHomeo_apply (p) : vcatHomeo h ι R p = vcat h p.1 p.2 := rfl
@[simp] theorem hcatHomeo_apply (p) : hcatHomeo h ι R p = hcat h p.1 p.2 := rfl

end Topology

variable [MeasurableSpace R] (μ : Measure R) [SigmaFinite μ]

theorem measurePreserving_cat :
    MeasurePreserving (fun p => cat h p.1 p.2)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => μ)
  have h2 := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) (catIdx h)
    (MeasurableEquiv.refl R) (fun _ => MeasurePreserving.id _)
  exact h2.comp h1

variable (ι) [Fintype ι]

theorem measurePreserving_vcat :
    MeasurePreserving (fun p => vcat h p.1 p.2)
      ((matMeasure _ ι μ).prod (matMeasure _ ι μ)) (matMeasure _ ι μ) :=
  measurePreserving_cat h (Measure.pi fun _ : ι => μ)

theorem measurePreserving_hcat :
    MeasurePreserving (fun p => hcat h p.1 p.2)
      ((matMeasure ι _ μ).prod (matMeasure ι _ μ)) (matMeasure ι _ μ) := by
  have h1 := (measurePreserving_matTranspose ι (Fin a) μ).prod
    (measurePreserving_matTranspose ι (Fin b) μ)
  exact (measurePreserving_matTranspose (Fin n) ι μ).comp
    ((measurePreserving_vcat h ι μ).comp h1)

end OAI.NumberTheory.Langlands.MGL
