module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Boxes
public import Mathlib.MeasureTheory.Constructions.Pi
import OAI.NumberTheory.Langlands.RestrictedProduct.ProductMeasure

/-!
# Restricted product commutes with finite powers, compatibly with measures
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

variable [∀ i, TopologicalSpace (R i)] (J : Type*) [Fintype J]

theorem isOpen_power (hA : ∀ i, IsOpen (A i)) (i : ι) :
    IsOpen {x : J → R i | ∀ j, x j ∈ A i} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => (hA i).preimage
    (show Continuous (fun x : J → R i => x j) from continuous_apply _)

/-- Transpose a vector of restricted families into a restricted family of vectors. -/
@[expose] def powerHomeo (hA : ∀ i, IsOpen (A i)) :
    (J → P) ≃ₜ (Πʳ i, [(J → R i), {x | ∀ j, x j ∈ A i}]) where
  toFun x := ⟨fun i j => x j i, eventually_all.mpr (fun j => (x j).eventually)⟩
  invFun y j := ⟨fun i => y i j, y.eventually.mono (fun _ h => h j)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine tendsto (fun i => tendsto_pi_nhds.mpr fun j =>
      ((continuous_eval i).comp (continuous_apply j)).tendsto x) ?_
    exact eventually_all.mpr fun j => eventually_prod hA ((continuous_apply j).tendsto x)
  continuous_invFun := by
    apply continuous_pi (A := fun _ : J => P)
    intro j
    apply (continuous_iff_continuousAt (Y := P)).mpr
    intro y
    exact tendsto (fun i => ((continuous_apply j).comp (continuous_eval i)).tendsto y)
      ((eventually_nhds_prod (isOpen_power J hA) y).mono fun _ h => h j)

@[simp] theorem powerHomeo_apply (hA : ∀ i, IsOpen (A i)) (x : J → P) (i : ι) (j : J) :
    powerHomeo J hA x i j = x j i := rfl

@[simp] theorem powerHomeo_symm_apply (hA : ∀ i, IsOpen (A i))
    (x : Πʳ i, [(J → R i), {x | ∀ j, x j ∈ A i}]) (j : J) (i : ι) :
    (powerHomeo J hA).symm x j i = x i j := rfl

variable [Countable ι] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, SecondCountableTopology (R i)]
  {μ : (i : ι) → Measure (R i)} [∀ i, SigmaFinite (μ i)]

omit [Countable ι] [∀ i, TopologicalSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, SecondCountableTopology (R i)] in
theorem power_mass (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    ∀ᶠ i in cofinite, Measure.pi (fun _ : J => μ i) {x | ∀ j, x j ∈ A i} = 1 := by
  filter_upwards [hμ] with i hi
  have : {x : J → R i | ∀ j, x j ∈ A i} = univ.pi (fun _ => A i) := by ext; simp
  rw [this, Measure.pi_pi]
  simp [hi]


/-- The transpose of finite independent copies is a restricted product measure. -/
theorem IsProductMeasure.power {ν : Measure P}
    (h : IsProductMeasure A μ ν) (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    IsProductMeasure _ (fun i => Measure.pi fun _ : J => μ i)
      ((Measure.pi fun _ : J => ν).map (powerHomeo J hA)) := by
  have := secondCountableTopology hA
  let B i := {x : J → R i | ∀ j, x j ∈ A i}
  let m := measure B (fun i => Measure.pi fun _ : J => μ i)
  have hm : IsProductMeasure B _ m := isProductMeasure (isOpen_power J hA) (power_mass J hμ)
  let e := powerHomeo J hA
  suffices he : (Measure.pi fun _ : J => ν) = m.map e.symm by
    rw [he, Measure.map_map e.measurable e.symm.measurable]
    simpa [e] using hm
  obtain ⟨w⟩ := h.finiteSpanningSetsIn hA hμ
  refine Measure.pi_eq_generateFrom (fun _ => (generate_boxes hA).symm)
    (fun _ => isPiSystem_boxes A) (fun _ => w) (fun U hU => ?_)
  choose s ms hs hsU using hU
  obtain ⟨T, hT⟩ := exists_finset_of_cofinite ((eventually_all.mpr hs).and hμ)
  have one i (hi : i ∉ T) j : μ i (s j i) = 1 := by rw [(hT i hi).1 j, (hT i hi).2]
  have mass j : ν (U j) = ∏ i ∈ T, μ i (s j i) := by
    rw [hsU, box, h _ (ms j) (hs j), tprod_eq_prod (s := T) (fun i hi => one i hi j)]
  let t i := univ.pi (fun j => s j i)
  have ht : ∀ᶠ i in cofinite, t i = B i := by
    filter_upwards [eventually_all.mpr hs] with i hi
    ext; simp [t, hi, B]
  have pre : e.symm ⁻¹' univ.pi U = box B t := by
    ext
    simp only [t, box, mem_preimage, mem_univ_pi, mem_ofPred, hsU, e, powerHomeo_symm_apply]
    exact forall_comm
  simp_rw [mass]
  rw [e.symm.measurableEmbedding.map_apply, pre, box,
    hm t (fun i => .univ_pi (fun j => ms j i)) ht]
  simp_rw [t, Measure.pi_pi]
  rw [tprod_eq_prod (s := T), Finset.prod_comm]
  intro i hi
  simp [one i hi]

end OAI.NumberTheory.Langlands.RestrictedProduct
