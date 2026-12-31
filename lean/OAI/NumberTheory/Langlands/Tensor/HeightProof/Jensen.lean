module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Bary
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Foot
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.TopologyContinuity
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Witness

import OAI.NumberTheory.Langlands.CAT0Jensen

/-! Price placement functions: Jensen along simultaneous barycenter. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open scoped BigOperators
open _root_.Filter

variable {X Y Z K : Type} [MetricSpace Y] [Field K] {p : Price Y K}

theorem continuous_placed (law : p.MetricLaw .trivial)
    [TopologicalSpace Z] {f : Z → X → Y} (hf : ∀ x, Continuous (fun z => f z x))
    (T : Test X K) :
    Continuous (fun z => value (p.along (f z)) T) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_value (Price.tendsto_along tendsto_const_nhds
    (Eventually.of_forall fun _ => law.toLaw) (fun x => ?_))
    (law.toLaw.along _) (fun _ => law.toLaw.along _) T
  simpa [law.gap_eq] using (tendsto_const_nhds (x := f z x)).dist ((hf x).tendsto z)

variable [CAT0 Y] [PlacementAPI]

theorem convex_placed (law : p.MetricLaw .trivial)
    (f g : X → Y) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (T : Test X K) :
    value (p.along (fun x => interp (f x) (g x) t)) T ≤
      (1-t)*value (p.along f) T + t*value (p.along g) T := by
  by_cases h : T = 0
  · simp [h,value_zero (law.toLaw.along _)]
  rw [← WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_mul,WithBot.coe_mul]
  simp only [← price_eq (law.toLaw.along _) h]
  induction T using Test.ind with
  | _ A u =>
    let z (x) := interp (f x) (g x) t
    change (p.along z).eval A u ≤
      ↑(1-t)*(p.along f).eval A u + ↑t*(p.along g).eval A u
    simp only [Price.along_eval]
    refine PlacementAPI.eval_convex law.toLaw rfl A u f g z
      (sub_nonneg.mpr hu) ht (by ring) ?_ ?_
    · intro x; rw [law.gap_eq,law.gap_eq,dist_comm,dist_interp_left _ _ ht hu]
    · intro x; rw [law.gap_eq,law.gap_eq,dist_interp_right _ _ ht hu]

theorem jensen [CompleteSpace Y] [Nonempty Y]
    {ι : Type} [Fintype ι] [Nonempty ι] (law : p.MetricLaw .trivial)
    (f : ι → X → Y) (T : Test X K) :
    value (p.along (fun x => bary (fun i => f i x))) T ≤
      𝔼 i, value (p.along (f i)) T := by
  obtain ⟨s,C,-,foot⟩ := exists_foot T
  obtain ⟨P,_,_,_,_,z,π,c,a,e⟩ := bary_family (fun x i => f i x) s
  let F (y) := value (p.along (fun x => π x y)) T
  have cont : Continuous F := continuous_placed law c T
  let R (y : P) (b : ℝ) := F y ≤ b
  have ep (i) : F (z i) = value (p.along (f i)) T :=
    foot.congr law.toLaw fun x hx => (e x hx).1 i
  have h := (isGeoMean_bary z).rel_real R
    (isClosed_le (cont.comp continuous_fst) continuous_snd)
    (by
      intro u b hb v d hd t ht hu
      have hi := convex_placed law (fun x => π x u) (fun x => π x v) ht hu T
      simp only [← a] at hi
      exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left hd ht)))
    (fun i => value (p.along (f i)) T) (fun i _ _ => (ep i).le)
  have eq : F (bary z) = value (p.along (fun x => bary (fun i => f i x))) T :=
    foot.congr law.toLaw fun x hx => (e x hx).2
  simpa [R,eq,Fintype.expect_eq_sum_div_card] using h

end OAI.NumberTheory.Langlands.Tensor.HeightProof
