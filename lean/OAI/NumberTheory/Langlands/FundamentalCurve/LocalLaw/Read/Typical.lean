module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField.RealFieldBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Arrays

/-!
# Typical determination at infinity

Part of reading P2 Prop. fc:localu:state-r. Countably infinite array.
Since readings determine costs and a Haar sequence is a.s. dense,
the universal-array recovery property gives recovery up to common
left gauge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (F : RealField D G)

include F in
lemma field_second : SecondCountableTopology G := by
  -- Embed into a space of real continuous functions.
  let f : C(G × G × G, ℝ) :=
    ⟨fun p => F.cost (p.1 * p.2.1) p.2.2 1, F.continuous.comp
      ((continuous_fst.mul continuous_snd.fst).prodMk
        (continuous_snd.snd.prodMk continuous_const))⟩
  have inj : Function.Injective (⇑f.curry) := by
    intro a b e
    apply mul_inv_eq_one.mp (F.faithful _ fun x => ?_)
    have h : F.cost (a * (b⁻¹*x)) x 1 = F.cost (b * (b⁻¹*x)) x 1 :=
      congrArg (fun g : C(G × G, ℝ) => g (b⁻¹*x, x)) e
    rwa [mul_inv_cancel_left, F.zero, ← mul_assoc] at h
  have := (f.curry.continuous.isClosedEmbedding inj).isEmbedding.metrizableSpace
  infer_instance

variable [T2Space G]

omit [IsTopologicalGroup G] in
lemma dense_determined (x y : ℕ → G) (hx : DenseRange x)
    (matchup : ∀ i j, i ≠ j → F.cost (y i) (y j) = F.cost (x i) (x j)) :
    ∃ a, ∀ i, F.cost (y i) (a*x i) 1 = 0 := by
  -- Extend the graph to an assignment on a larger set
  -- containing representatives of *every* state.
  let S := closure (range fun i => (x i, y i))
  have inS (i : ℕ) : (x i, y i) ∈ S := subset_closure (mem_range_self i)
  have allS (g : G) : g ∈ Prod.fst '' S :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact ⟨_, inS i, rfl⟩)
      ((isClosed_closure.isCompact.image continuous_fst).isClosed) (hx g)
  let X (i : S × ℕ) := i.1.val.1
  let Y (i : S × ℕ) := i.1.val.2
  have e (t : D) : S ×ˢ S ⊆ {p | F.cost p.1.2 p.2.2 t = F.cost p.1.1 p.2.1 t} := by
    unfold S
    rw [← closure_prod_eq]
    refine closure_minimal ?_ (isClosed_eq
      (F.continuous.comp (continuous_fst.snd.prodMk (continuous_snd.snd.prodMk continuous_const)))
      (F.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk continuous_const))))
    rintro ⟨_,_⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    apply congrFun
    by_cases ne : i = j
    · subst j
      simpa using F.gauge (y i * (x i)⁻¹) (x i) (x i)
    exact matchup _ _ ne
  have covers : ∀ g, ∀ s : Finset (S × ℕ), ∃ i ∉ s, X i = g := by
    intro g s
    obtain ⟨u,hu,eq⟩ := allS g
    have inj : Function.Injective (fun i : ℕ => ((⟨u, hu⟩ : S), i)) :=
      fun _ _ h => congrArg Prod.snd h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (infinite_range_of_injective inj).exists_notMem_finset s
    exact ⟨_,hi,eq⟩
  obtain ⟨a,h⟩ := F.recover X Y covers (fun i j _ => funext fun t =>
    @e t (i.1, j.1) ⟨i.1.prop,j.1.prop⟩)
  exact ⟨a, fun i => h (⟨_, inS i⟩, 0)⟩

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma hit_open {s : Set G} (hs : IsOpen s) (ne : s.Nonempty) :
    ∀ᵐ x ∂haarProb (ℕ → G), ∃ i, x i ∈ s := by
  let P := haarProb (ℕ → G)
  let miss := {x : ℕ → G | ¬∃ i, x i ∈ s}
  have hm : MeasurableSet miss := by
    change MeasurableSet {x : ℕ → G | ∃ i, x i ∈ s}ᶜ
    rw [ofPred_exists]
    exact (MeasurableSet.iUnion fun i =>
      hs.measurableSet.preimage (measurable_pi_apply i)).compl
  obtain ⟨x₀, hx⟩ := ne
  obtain ⟨f, zero, one, bdd⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := G) (x := x₀)) hs.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa))
  have h₀ := (Haar G).nonneg f.continuous fun x => (bdd x).1
  have h₁ : (Haar G).expect f < 1 := by
    have z : f x₀ = 0 := zero rfl
    have h := full_haar G (fun x => 1 - f x) (continuous_const.sub f.continuous)
      (fun x => sub_nonneg.mpr (bdd x).2) ⟨x₀, by simp [z]⟩
    rwa [Mean.expect_sub, Mean.expect_const, sub_pos] at h
  change P miss = 0
  suffices hp : P.real miss ≤ 0 by
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hp measureReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁) (.of_forall fun n => ?_)
  let g (x : ℕ → G) := ∏ i ∈ Finset.range n, f (x i)
  have cg : Continuous g := by unfold g; fun_prop
  have eq : EqOn (fun _ => (1:ℝ)) g miss := by
    intro x hx
    exact (Finset.prod_eq_one fun i _ => one (fun h => hx ⟨i,h⟩)).symm
  calc
    P.real miss = ∫ _ in miss, (1 : ℝ) ∂P := by simp
    _ = ∫ x in miss, g x ∂P := setIntegral_congr_fun hm eq
    _ ≤ ∫ x, g x ∂P := setIntegral_le_integral
      (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (bdd _).1)
    _ = (Haar G).expect f ^ n := by
      rw [← haar_integral cg]
      simpa only [Finset.prod_const,Finset.card_range] using
        independent (Finset.range n) (fun _ => f) (fun _ => f.continuous)

open TopologicalSpace in
private lemma dense_haar :
    ∀ᵐ x ∂haarProb (ℕ → G), DenseRange x := by
  have b := isBasis_countableBasis G
  have h : ∀ᵐ x ∂haarProb (ℕ → G), ∀ s ∈ countableBasis G, s.Nonempty → ∃ i, x i ∈ s := by
    rw [ae_ball_iff (countable_countableBasis G)]
    intro s hs
    by_cases ne : s.Nonempty
    · simpa [ne] using hit_open (b.isOpen hs) ne
    · simp [ne]
  filter_upwards [h] with x hx
  exact b.dense_iff.mpr fun s hs ne =>
    let ⟨i, hi⟩ := hx s hs ne
    ⟨_, hi, mem_range_self i⟩

variable [AtInfinity D]

/-- In the countably infinite array, Haar states are a.s. determined
(up to one common gauge) by the measures. In fact, simultaneously
for all price assignments. `Read.field_second` supplies second
countability. Use Borel measurable space. -/
theorem typical :
    ∀ᵐ x ∂haarProb (ℕ → G), ∀ z : ℕ → ℝ, (∀ i, 0 < z i) →
      ∀ y : ℕ → G,
        (∀ i j, i ≠ j →
          F.kernel.S (z i) (z j) (y i) (y j) = F.kernel.S (z i) (z j) (x i) (x j)) →
        ∃ a, ∀ i, F.cost (y i) (a*x i) 1 = 0 := by
  filter_upwards [dense_haar] with x hx z hz y h
  exact dense_determined F x y hx (fun i j ne =>
    (F.eq_iff (hz _) (hz _) ..).mp (h i j ne))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
