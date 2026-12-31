module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Inn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cushion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Commence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! # Preparing an inn -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable {κ : Type} [Countable κ]
variable (v : R.Place) (c : I → ℝ) (X : κ → I → m.H.Bundle)

private lemma high [U.CI] (q : ∀ j i, Cert k (X j i)) :
    ∃ b ε : I → ℝ, (∀ i, 0 < b i) ∧ (∀ i, 0 < ε i) ∧ Tendsto ε U.f (𝓝 0) ∧
      Tendsto (c + b) U.f atTop ∧
      ∀ j w, Tendsto (fun i => (q j i).err (w + (c + b) i)) U.f (𝓝 0) := by
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨f⟩ := nonempty_embedding_nat κ
  let ε (i) : ℝ := 1 / (g i + 1 : ℝ)
  have pos i : 0 < ε i := by unfold ε; positivity
  have hε : Tendsto ε U.f (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hg
  have level i : ∃ b : ℝ, 0 < b ∧ g i ≤ c i + b ∧
      ∀ j, f j ≤ g i → (q j i).err (-g i + (c i + b)) ≤ ε i := by
    have fin : (f ⁻¹' Set.Iic (g i)).Finite := (Set.finite_Iic _).preimage f.injective.injOn
    have tc : Tendsto (fun b => c i + b) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    refine ((eventually_gt_atTop (0 : ℝ)).and ((tc.eventually (eventually_ge_atTop _)).and ?_)).exists
    apply (eventually_all_finite fin).mpr
    intro j _
    have h : Tendsto (fun b => (q j i).err (-g i + (c i + b))) atTop (𝓝 0) :=
      (q j i).here.den.tendsto_dNeg.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ _ tc))
    exact h.eventually (ge_mem_nhds (pos i))
  choose b bp hi e using level
  have top : Tendsto (fun i => (g i : ℝ)) U.f atTop := tendsto_natCast_atTop_atTop.comp hg
  refine ⟨b,ε,bp,pos,hε,tendsto_atTop_mono hi top,fun j w => ?_⟩
  refine squeeze_zero' (.of_forall fun i => Cert.err_nonneg ..) ?_ hε
  filter_upwards [hg.eventually (eventually_ge_atTop (f j)),
    top.eventually (eventually_ge_atTop (-w))] with i jle wle
  exact ((q j i).err_anti (add_le_add (neg_le.mp wle) le_rfl)).trans (e i j jle)

variable [DeviationAPI]
variable [GoodModelAPI]
variable [LimitSpecAPI]
variable [SampleAPI] [EvalMPAPI] [EvalRank]
variable [SetupPricesAPI] [RatesAPI]
variable [KernelAPI] [SceneAPI]

variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}

private lemma reserve [U.CI] (k : Kit l m) (r : Ballot a F l m l' m') :
    ∃ n : Inn a k v c, ∀ j, n.Ready r (X j) := by
  let := r.ambient
  let q j i := (Cert.exists_cert k (X j i)).some
  obtain ⟨b,ε,hb,p,hε,tall,hq⟩ := high (U := U) c X q
  let f i := (Cushion.exists_cushion k (hb i) (p i)).some
  let n : Inn a k v c :=
    ⟨⟨fun i => (f i).bundle,b⟩, tall, by
      apply (down_peaks k).mp
      refine ⟨?_, squeeze_zero (fun _ => Bundle.dAbs_nonneg ..)
        (fun i => (f i).dAbs.le) hε⟩
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hε
      exact .of_forall fun i => by simpa [Real.norm_eq_abs, abs_sub_comm] using (f i).rank.le⟩
  refine ⟨n,fun j => ⟨fun g _ h => ?_⟩⟩
  choose s e using fun i => (f i).adjust (q j i)
  exact n.depot.issue r g (g.peaks_iff.mpr h) s (fun w =>
    squeeze_zero (fun i => Cert.err_nonneg ..) (fun i => e i _) (hq j w))

theorem BookingAPI.complete : BookingAPI where
  book k r _ _ v c X := reserve v c X k r

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
