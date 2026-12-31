module

public import OAI.NumberTheory.Langlands.Law.Payoff
public import OAI.NumberTheory.Langlands.Law.Realizable
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.Law.LinearEval
import OAI.NumberTheory.Langlands.Law.Net

/-! # Uniform bipartite mixing

Follows neutral:mixing, replacing the functional analysis step by the
greedy finite-sample argument in `Empirical`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open Filter
open scoped Topology

structure Batch (C : Ac.{0}) where
  n : ℕ
  left : Fmt C (Fin n)
  bound : ℝ

variable {A C : Ac.{0}} [Abel A] [Tensor A] [Measured A]

abbrev BiChart.readout (P : BiChart C A) : Check C A → ℝ := P.eval (AF.id A)

/-- Match prescribed finite checks and batches (test formats with bounded
coefficients). -/
structure GoodSample (L : TLaw C A) (u : Finset (Check C A)) (v : Finset (Batch C))
    (ε : ℝ) (P : BiChart C A) : Prop where
  close : ∀ k ∈ u, |P.readout k - L.target k| ≤ ε
  batch : ∀ b ∈ v, ∀ q : Fmt A (Fin b.n), q.size ≤ b.bound →
    |(P.fmt b.left).value q - L ⟨_,b.left,q⟩| ≤ ε

def Mixed (L : TLaw C A) : Prop :=
  ∀ u v, ∀ ε > 0, ∃ P, GoodSample L u v ε P

variable {L : TLaw C A}

theorem Realizable.mixed [TensorMeasured A] [AllLengths A] [QLinear A] [LadderAPI]
    (h : Realizable L) (hs : HasSeed A) : Mixed L := by
  obtain ⟨B,hs⟩ := hs
  obtain ⟨I,U,P,-,t⟩ := net_ci h
  have tp := tendsto_pi_nhds.mp t
  intro u v ε pe
  let K := ↥v × Bool
  let row (b : Batch C) i := (P i).fmt b.left
  let s : K → Signal I := fun ⟨⟨b,_⟩,d⟩ =>
    signal (row b) (fun q => L ⟨_,b.left,q⟩) b.bound (cond d 1 (-1))
  have reg : ∀ k, (s k).Regular U.f := by
    rintro ⟨⟨b,_⟩,d⟩
    let m := L.mass b.left.src + L.mass b.left.tgt
    have len : Tendsto (fun i => (row b i).size) U.f (𝓝 m) :=
      (tp (.tail b.left.src)).add (tp (.head b.left.tgt))
    exact regular_signal (row b) (fun q => L ⟨_,b.left,q⟩) U.f hs (fun q => tp (.test ⟨_,b.left,q⟩))
      (len.eventually (ge_mem_nhds (lt_add_one m))) _ _ (by cases d <;> simp)
  let R := {i | ∀ k ∈ u, |(P i).readout k - L.target k| ≤ ε}
  have hu : R ∈ U.f :=
    (eventually_all_finset u).mpr fun k _ =>
      (Metric.tendsto_nhds.mp (tp k) ε pe).mono fun _ h =>
        (Real.dist_eq _ _ ▸ h.le)
  obtain ⟨n,pn,j,hj,g⟩ := ((eventually_gt_atTop 0).and
    (Signal.empirical s U.f reg R hu pe)).exists
  obtain ⟨Q,e⟩ := BiChart.in_range_smul
    (BiChart.in_range_sum (AF.id A) Finset.univ (fun i => P (j i)))
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have avg (k) : Q.readout k = (∑ i, (P (j i)).readout k) / n := by
    rw [div_eq_inv_mul]
    simpa using congrFun e k
  have np : (0:ℝ) < n := by positivity
  refine ⟨Q,?_,?_⟩
  · intro k hk
    rw [avg, div_sub' np.ne', abs_div, abs_of_pos np, div_le_iff₀ np]
    have sum := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hj i k hk)
    simpa [Finset.sum_sub_distrib, mul_comm] using sum
  · intro b hb q hq
    have one (d : Bool) :
        cond d (1:ℝ) (-1) * ((Q.fmt b.left).value q - L ⟨_,b.left,q⟩) ≤ ε := by
      let k := Check.test ⟨_,b.left,q⟩
      change _ * (Q.readout k - _) ≤ _
      rw [avg,mul_sub,← mul_div_assoc,Finset.mul_sum]
      exact g ⟨⟨b,hb⟩,d⟩ ⟨q,hq⟩
    exact abs_sub_le_iff.mpr ⟨by simpa using one true, by simpa using one false⟩

theorem Mixed.uniform (h : Mixed L) :
    ∃ (I : Type) (U : UFrame I) (P : I → BiChart C A),
      U.CI ∧
      (∀ k, Tendsto (fun i => (P i).readout k) U.f (𝓝 (L.target k))) ∧
      (∀ (b : Batch C) (ε : ℝ), 0 < ε →
        ∀ᶠ i in U.f, ∀ q : Fmt A (Fin b.n), q.size ≤ b.bound →
          |((P i).fmt b.left).value q - L ⟨_,b.left,q⟩| ≤ ε) := by
  classical
  let D := Finset (Check C A) × Finset (Batch C) × ({r : ℝ // 0 < r})ᵒᵈ
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1,one_pos⟩⟩
  obtain ⟨I,U,r,ci,t⟩ := subnet_ci (atTop : Filter D)
  choose P g using fun i => h (r i).1 (r i).2.1 _ (OrderDual.ofDual (r i).2.2).property
  refine ⟨I,U,P,ci,fun k => Metric.tendsto_nhds.mpr fun ε p => ?_,fun b ε p => ?_⟩
  · let d : D := ({k},∅, OrderDual.toDual ⟨ε/2,half_pos p⟩)
    filter_upwards [t.eventually (eventually_ge_atTop d)] with i hi
    rw [Real.dist_eq]
    exact ((g i).close k (hi.1 (Finset.mem_singleton_self _))).trans_lt
      (lt_of_le_of_lt hi.2.2 (half_lt_self p))
  · let d : D := (∅,{b}, OrderDual.toDual ⟨ε,p⟩)
    filter_upwards [t.eventually (eventually_ge_atTop d)] with i hi
    exact fun q hq => ((g i).batch b (hi.2.1 (Finset.mem_singleton_self _)) q hq).trans hi.2.2

end OAI.NumberTheory.Langlands.Law

