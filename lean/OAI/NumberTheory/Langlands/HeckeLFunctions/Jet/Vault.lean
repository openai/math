module

public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ED.Horizontal

/-!
# Sequences of tapes realizing vectors efficiently
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
variable {d : Type} [Fintype d]
local notation "σ" => B.heightScalar

structure Dawn (U : Width d) (A : Diagram d L.H.B) : Prop where
  horiz : L.hScalar.Horizontal A
  rank : brank (A 0) = 1
  pos : Bundle.dNeg (R := L.H) (A U) 0 = 0

structure Rises (A : ℕ → Diagram d L.H.B) (z : (d → ℂ) →ₗ[ℂ] (σ).H) : Prop where
  vec x : Tendsto (fun n => (σ).vec (L.realDiagram (A n)) x) atTop (𝓝 (z x))
  gram x y : Tendsto (fun n => gram (A n) x y) atTop (𝓝 ⟪z y,z x⟫_ℂ)

def Image (U : Width d) (z : (d → ℂ) →ₗ[ℂ] (σ).H) : Prop :=
  ∃ A : ℕ → Diagram d L.H.B, (∀ n, Dawn L U (A n)) ∧ Rises L A z

def Vault : Prop :=
  ∀ {d : Type} [Fintype d] (U : Width d) (z : (d → ℂ) →ₗ[ℂ] (σ).H),
    (∀ x, z x ∈ L.height) → Image L U z

section
omit [Division]
private lemma on_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : Module.Basis d ℂ (d → ℂ)) (f : ℕ → (d → ℂ) →ₗ[ℂ] E)
    (v : (d → ℂ) →ₗ[ℂ] E)
    (h : ∀ i, Tendsto (fun n => f n (e i)) atTop (𝓝 (v (e i)))) (x) :
    Tendsto (fun n => f n x) atTop (𝓝 (v x)) := by
  rw [← e.sum_repr x]
  simp_rw [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ => (h i).const_smul _
end

variable [PencilExtension.{0}] {L}

private lemma rise (e : Module.Basis d ℂ (d → ℂ)) (hs : L.hScalar.Valid)
    {A : ℕ → Diagram d L.H.B} {z : (d → ℂ) →ₗ[ℂ] (σ).H}
    (h : ∀ n, L.hScalar.Horizontal (A n))
    (hv : ∀ i, Tendsto (fun n => (σ).vec (L.realDiagram (A n)) (e i)) atTop (𝓝 (z (e i))))
    (hg : ∀ i j, Tendsto (fun n => gram (A n) (e i) (e j)) atTop
      (𝓝 ⟪z (e j),z (e i)⟫_ℂ)) : Rises L A z := by
  refine ⟨on_basis e _ z hv,?_⟩
  let ok x y := Tendsto (fun n => gram (A n) x y) atTop (𝓝 ⟪z y,z x⟫_ℂ)
  have swap {x y} (r : ok x y) : ok y x := by
    unfold ok at *
    rw [← inner_conj_symm]
    exact r.star.congr fun n => (h n).conj_gram hs _ _
  have extend {y} (r : ∀ i, ok (e i) y) (x) : ok x y :=
    on_basis e (fun n => {
        toFun x := gram (A n) x y
        map_add' _ _ := (h n).gram_add_left hs ..
        map_smul' _ _ := (h n).gram_smul_left hs ..
      }) (((innerSL ℂ (z y)).toLinearMap).comp z) r x
  exact fun x _ => extend (fun i => swap (extend (hg · i) _)) x

lemma Image.limit (hs : L.hScalar.Valid)
    {u : ℕ → (d → ℂ) →ₗ[ℂ] (σ).H} {z : (d → ℂ) →ₗ[ℂ] (σ).H} {U : Width d}
    (h : ∀ i, Image L U (u i)) (hz : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (z x))) :
    Image L U z := by
  choose A ha r using h
  let e := Pi.basisFun ℂ d
  let δ (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have make n : ∃ m, (∀ i, dist ((σ).vec (L.realDiagram (A n m)) (e i))
      (u n (e i)) < δ n) ∧ (∀ i j, dist (gram (A n m) (e i) (e j))
      ⟪u n (e j),u n (e i)⟫_ℂ < δ n) := by
    have p : 0 < δ n := by unfold δ; positivity
    exact ((eventually_all.mpr fun i => Metric.tendsto_nhds.mp ((r n).vec (e i)) _ p).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j =>
        Metric.tendsto_nhds.mp ((r n).gram (e i) (e j)) _ p)).exists
  choose m v g using make
  refine ⟨_, fun n => ha n (m n), rise e hs (fun n => (ha n _).horiz) ?_ ?_⟩
  · exact fun i => (hz _).congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le (v n i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · exact fun i j => ((hz _).inner (hz _)).congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le (g n i j).le) tendsto_one_div_add_atTop_nhds_zero_nat)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
