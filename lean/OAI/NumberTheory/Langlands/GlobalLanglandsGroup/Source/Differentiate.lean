module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Arena
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.AutRealization
import OAI.NumberTheory.Langlands.HilbRep.Operator
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic

/-!
# Transferring Lie algebra operators

We consider families of smoothers `T`, defined on all unitary
representations, that are compatible in the sense of being
represented by a common element of the arena algebra. On applying
a Lie algebra element we can do the same, by differentiating
in operator norm.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

open LieTheory.Langlands

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {P : Source (MGL n (Adele F))}

local notation "G" => MGL n (Adele F)

/-- A smoothing operator for each representation. -/
abbrev Family (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  (Q : Source (MGL n (Adele F))) → Q.π →L[ℂ] Q.π.ASmooth

/-- This family has a representative in the algebra. -/
def Transfers (P : Source G) (T : Family F n) : Prop :=
  ∃ a : P.A, ∀ {Q} (R : Interpret P Q), R.rep a = Q.π.aVal.comp (T Q)

abbrev cut (S : AutoApprox n F) (i : ℕ) : Family F n := fun Q => S.op Q.π i

def prob (S : AutoApprox n F) (i : ℕ) : ProbabilityMeasure G :=
  ⟨S.μ i, inferInstance⟩

lemma mean_cut (P : Source G) (S : AutoApprox n F) (i : ℕ) :
    P.mean (prob S i) = P.π.aVal.comp (cut S i P) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mean_apply]
  exact (S.aVal_op P.π i x).symm

lemma transfers_cut (P : Source G) (S : AutoApprox n F) (i : ℕ) :
    P.Transfers (cut S i) := by
  refine ⟨P.meanA (prob S i), ?_⟩
  intro Q R
  rw [R.mean, mean_cut]

abbrev concreteInterpret (P : Source G) : Interpret P P where
  rep := P.concrete
  contract a := (P.concrete_norm a).le
  orbit _ := rfl
  mean _ := rfl

namespace Transfers

variable {T : Family F n}

lemma post (h : P.Transfers T) (g : G) :
    P.Transfers (fun Q => (Q.π.aρ g).comp (T Q)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨P.orbit g * a, ?_⟩
  intro Q R
  rw [map_mul, R.orbit, ha]
  exact ContinuousLinearMap.ext fun x => (Q.π.aVal_aρ ..).symm

lemma pre (h : P.Transfers T) (μ : ProbabilityMeasure G) :
    P.Transfers (fun Q => (T Q).comp (Q.mean μ)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a * P.meanA μ, ?_⟩
  intro Q R
  rw [map_mul, ha, R.mean]
  rfl

private lemma diff (h : P.Transfers T) (X : LieAlg (ArchGL n F)) :
    P.Transfers (fun Q => (Q.π.adρ X).comp (T Q)) := by
  obtain ⟨a, ha⟩ := h
  let f (t : ℝ) := P.orbit (ofArch (LieAlg.exp (t • X))) * a
  let s (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (f t - f 0)
  let D (Q : Source G) := Q.π.aVal.comp ((Q.π.adρ X).comp (T Q))
  have hd {Q} (R : Interpret P Q) :
      Tendsto (fun t => R.rep (s t)) (𝓝[≠] 0) (𝓝 (D Q)) := by
    have hq := Q.π.hasDerivAt_ρ_comp Q.unitary (T Q) X
    rw [hasDerivAt_iff_tendsto_slope] at hq
    refine hq.congr' (.of_forall fun t => ?_)
    simp only [slope_def_module, sub_zero, s, f, map_smul, map_sub, map_mul, R.orbit, ha]
    rw [Complex.coe_smul]
    rfl
  have hp := hd P.concreteInterpret
  let b : P.A := ⟨D P, P.closed_A.mem_of_tendsto hp (.of_forall fun t => (s t).property)⟩
  have hb : Tendsto s (𝓝[≠] 0) (𝓝 b) := tendsto_subtype_rng.mpr hp
  refine ⟨b, ?_⟩
  intro Q R
  have hc : Continuous R.rep :=
    (R.rep.toLinearMap.mkContinuous 1 fun z => (R.contract z).trans (one_mul _).symm.le).continuous
  exact tendsto_nhds_unique ((hc.tendsto b).comp hb) (hd R)

lemma derivative (h : P.Transfers T) (xs : List (LieAlg (ArchGL n F))) :
    P.Transfers (fun Q => (Q.π.adρs xs).comp (T Q)) := by
  induction xs with
  | nil => exact h
  | cons X xs ih => exact ih.diff X

/-- Uniform bound for any family with transfer (on representations
admitting an interpretation). -/
lemma semi_bound (h : P.Transfers T) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Q} (_ : Interpret P Q) x,
      Q.π.aSemi d (T Q x) ≤ B * ‖x‖ := by
  obtain ⟨B, hB, hp⟩ := Seminorm.bound_of_continuous_normedSpace
    ((P.π.aSemi d).comp (T P).toLinearMap)
    ((P.π.continuous_aSemi d).comp (T P).continuous)
  refine ⟨B, hB.le, ?_⟩
  intro Q R x
  rw [Q.π.aSemi_le_iff]
  intro xs hl hn
  obtain ⟨a, ha⟩ := h.derivative xs
  change ‖(Q.π.aVal.comp ((Q.π.adρs xs).comp (T Q))) x‖ ≤ _
  rw [← ha R]
  refine ((R.rep a).le_opNorm x).trans <|
    mul_le_mul_of_nonneg_right ((R.contract a).trans ?_) (norm_nonneg _)
  rw [← P.concrete_norm, show P.concrete a = _ from ha P.concreteInterpret]
  refine ContinuousLinearMap.opNorm_le_bound _ hB.le fun y => ?_
  exact (P.π.aSemi_le_iff d (T P y) _).mp (hp y) xs hl hn

end Transfers

variable (F n)

/-- Internal prerequisites on smooth levels. -/
class Levels : Prop where
  openK {m : ℕ} (hm : 0 < m) :
    ∀ᶠ k : FinGL n F in 𝓝 1, (k : G) ∈ levelK n F m
  exists_level (π : HilbRep G) (v : π.ASmooth) :
    ∃ m : ℕ, 0 < m ∧ v ∈ π.aLevel m
  translates {K : Set G} (hK : IsCompact K) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ ∀ (π : HilbRep G), ∀ g ∈ K,
      Set.MapsTo (π.aρ g) (π.aLevel m) (π.aLevel k)
  complete (π : HilbRep G) {m : ℕ} (hm : 0 < m) : CompleteSpace (π.aLevel m)
  smooth (π : HilbRep G) (r : AutoRealization π) (v : π.ASmooth) (g : G) :
    Smooth (fun a : ArchGL n F => r.form v (g * ofArch a))
  cut_level {m : ℕ} (hm : 0 < m) (S : AutoApprox n F) :
    ∃ μ : ProbabilityMeasure G, ∀ Q : Source G,
      (∀ i x, S.op Q.π i (Q.mean μ x) ∈ Q.π.aLevel m) ∧
      ∀ v ∈ Q.π.aLevel m, Q.mean μ (Q.π.aVal v) = Q.π.aVal v

variable {F n}

lemma softApprox [Levels F n] (P : Source G) (S : AutoApprox n F) : P.HasSoftApprox := by
  intro x ε hε
  obtain ⟨i, hi⟩ := ((S.tendsto P.π x).eventually (Metric.ball_mem_nhds x hε)).exists
  refine ⟨P.meanA (prob S i), ?_, ?_⟩
  · refine continuous_induced_rng.mpr ?_
    change Continuous fun g => (P.π.ρ g).comp (P.mean (prob S i))
    rw [mean_cut]
    exact P.π.continuous_ρ_comp P.unitary _ ((Levels.openK (F := F) (n := n) (S.m_pos i)).mono
      fun k hk y => P.π.mem_aLevel_iff.mp (S.mem P.π i y) (k : G) hk)
  · change ‖P.mean (prob S i) x - x‖ < ε
    rw [mean_cut]
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hi

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source
