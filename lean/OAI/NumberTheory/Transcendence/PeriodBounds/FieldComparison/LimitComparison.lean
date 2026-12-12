module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.JointSupport
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.LimitLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.PlaceLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FiniteComparison
import Mathlib.Algebra.AlgebraicCard

/-!
## Putting the roof on

Now that we have the limit laws and the number field bridge
inequality, it's easy to transfer the latter too.

Modified: also pass to the limit for movement rewards.
-/
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

variable {X : Type} [Fintype X] [Nonempty X] (r : SweepEstimates)

private def eye (v : RPlace) (L : Layout Plane X) (x : X → qbar) : Probe v where
  I := Unit
  J := Empty
  X _ := X
  layout _ := L
  tensor _ := x
  coeff := Empty.elim
  test _ a := a ()
  cont _ := continuous_apply ()

variable {t : ℝ} {b : ∀ n, ConicProfile (r.F.K n)} {B : ConicProfile qbar}
    (D : ∀ n, Portion (b n) t) (S : Sheet B Set.univ t)

private def Reads : Prop :=
  ∀ v (q : Probe v), Tendsto (fun n => q.stage r.F (D n)) r.U (𝓝 (q.cloud S))

private lemma reads_mean (h : Reads r D S)
    (L : Layout Plane X) (x : X → qbar) (v : RPlace) :
    Tendsto (fun n => (D n).mean v L (r.F.rep n ∘ x)) r.U (𝓝 (S.mean v trivial L x)) := by
  have e := h v (eye v L x)
  cases v <;> exact e

private lemma pays (ht : 0 < t) (pf : ∀ n, (D n).PF)
    (c : BenchLimit r.F r.U b B)
    (h : Reads r D S) : S.Bridge := by
  intro Y _ _ L N x hx g d hg hd spread s _ top fee sum bound
  have m : Tendsto (fun n => (b n).margin L N (r.F.rep n ∘ x) g d) r.U
      (𝓝 (B.margin L N x g d)) :=
    ((c L x).add_const _).sub (c N x)
  have w := tendsto_finsetSum s.attach (fun v _ =>
    (reads_mean r D S h L x v.val).sub (c L x))
  refine le_of_tendsto_of_tendsto
    (((m.const_mul _).const_sub _).sub_const _) (w.add_const _) ?_
  filter_upwards [r.rep x, r.rep_ne hx] with n e ne
  have p := bridge (D n) s ht (pf n) ne hg hd spread top fee sum (fun v => by
    rw [← tailFee_push (r.F.inc n), e]
    exact bound v)
  rw [← Finset.sum_attach] at p
  exact p

public theorem glisten : PriceUltralimit := by
  intro F ex P U free
  let r : SweepEstimates := ⟨F, ex, U, free⟩
  obtain ⟨B, c⟩ := r.bench (fun n => (P n).bench)
  choose S s h using (fun t ht => SweepEstimates.gleam (r := r) (fun n => (P n).portion t ht) c)
  exact ⟨⟨B, S, fun t ht =>
    pays r _ _ ht (fun n => (P n).pf t ht) c (h t ht)⟩, c, h, s⟩

public lemma draught_of
    (havePrice : ∀ (K : Type) [Field K] [NumberField K], RootI K → Nonempty (Prices K)) :
    CompatibleLocalPrices := by
  refine ⟨?_, fun F ex P U free => (glisten F ex P U free).imp
    fun _ h => ⟨h.1, h.2.1⟩⟩
  intro s hs
  obtain ⟨i, _⟩ := standard
  have : Countable qbar := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨a, m, l⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset qbar)
  let g n := insert i.val s ∪ (a n : Set qbar)
  let F : Fields := {
    K n := IntermediateField.adjoin ℚ (g n)
    finite n :=
      have : Finite (g n) := ((hs.insert _).union (a n).finite_toSet).to_subtype
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x) }
  have up n : g n ⊆ F.K n := IntermediateField.subset_adjoin ..
  refine ⟨F, fun n k h => IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ (Finset.coe_subset.mpr (m h))), fun x => ?_, fun n => ?_⟩
  · exact (l.eventually (eventually_ge_atTop {x})).mono
      fun n h => up n (.inr (h (Finset.mem_singleton_self x)))
  · obtain ⟨j, _⟩ := stage_i i F n (up n (.inl (.inl rfl)))
    exact ⟨fun _ h => up n (.inl (.inr h)), @havePrice _ _ (F.number n) j⟩

private lemma roof (d : CompatibleLocalPrices) :
    ∃ (r : SweepEstimates) (p : ∀ n, Prices (r.F.K n)) (R : Roof qbar Set.univ),
      BenchLimit r.F r.U (fun n => (p n).bench) R.bench ∧
      ∀ t ht, Reads r (fun n => (p n).portion t ht) (R.sheet t ht) := by
  obtain ⟨F, _, ex, h⟩ := d.1 ∅ Set.finite_empty
  exact ⟨⟨F, ex, Ultrafilter.of atTop, Ultrafilter.of_le _⟩, fun n => (h n).2.some,
    d.2 F ex _ _ (Ultrafilter.of_le _)⟩

public theorem AdelicPriceExistence.of_prerequisites : CompatibleLocalPrices → AdelicPriceExistence := by
  intro d
  obtain ⟨_, _, R, _⟩ := roof d
  exact ⟨R⟩

/-- A consequence for variable movements (*p-adic Schanuel* route). -/
public theorem draught_gift (d : CompatibleLocalPrices) :
    ∃ (B : ConicProfile qbar) (S : Sheet B Set.univ 1),
      ∀ {X : Type} [Fintype X] [Nonempty X] {L N : Layout Plane X} {f}, Move 1 L N f →
        ∀ {x : X → qbar}, x ≠ 0 → (∀ i, IsIntegral ℤ (x i)) →
        ∀ v : RPlace, 2 * B.log N x - B.log L x + f ≤
          S.mean v trivial L x + if v = none then 0 else tailFee none x := by
  obtain ⟨r, p, R, c, h⟩ := roof d
  refine ⟨_, R.sheet 1 zero_lt_one, ?_⟩
  intro Y _ _ L N f hm x hx ix v
  refine le_of_tendsto_of_tendsto
    ((((c N x).const_mul _).sub (c L x)).add_const _)
    ((reads_mean r _ _ (h 1 zero_lt_one) L x v).add_const _) ?_
  filter_upwards [r.rep x, r.rep_ne hx] with n e ne
  have ints : ∀ i, IsIntegral ℤ ((r.F.rep n ∘ x) i) := fun i =>
    (isIntegral_algHom_iff (r.F.inc n).toIntAlgHom (r.F.inc n).injective).mp
      (show IsIntegral ℤ ((r.F.inc n ∘ r.F.rep n ∘ x) i) by rw [e]; exact ix i)
  have day := gift ((p n).portion 1 zero_lt_one) ((p n).pf _ _) hm ne ints v
  rw [← tailFee_push (r.F.inc n), e] at day
  exact day

public theorem CompatibleLocalPrices.of_prerequisites : RationalTests.Stock → CompatibleLocalPrices := by
  intro stock
  apply draught_of
  intro K _ _ i
  have : NumberField.IsTotallyComplex K := ⟨fun v => i.isComplex v⟩
  exact RationalTests.Stock.available K

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
