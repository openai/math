module

public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.NumberTheory.Langlands.Tensor.CalibrationAPI
import Mathlib.MeasureTheory.Integral.Average
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.Tensor.Sums
import OAI.NumberTheory.Langlands.Mean.Separation
import OAI.NumberTheory.Langlands.Mean.RMK

/-!
# Single-witness minimax with stationarity

As in P1's move from height to local laws, affordability on all joint
tensors lets us take probability measures making all tensors affordable.
Here we also fold in stationarity for an amenable action. We first
separate to get a mean on the compact product of comparison sets,
then average for stationarity, and use RMK for marginals.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

open MeasureTheory Filter Topology

variable {X K : Type} [PseudoMetricSpace X] [Field K]

section

variable {L : Type} [Field L]
variable {H : Price X K} {f : K →+* L} {τ : Tariff L}

private abbrev Good (H : Price X K) (f : K →+* L) (τ : Tariff L) :=
  {q : Price X L // q.Compares H f τ}

end

local instance {L : Type} [Field L] {H : Price X K} {f : K →+* L} {τ : Tariff L} :
    CompactSpace (Good H f τ) :=
  isCompact_iff_compactSpace.mp (isCompact_compares ..)

section
variable {L : Type} [Field L]
variable {H : Price X K} {f : K →+* L} {τ : Tariff L}
variable {α β : Type} [Finite α] [Finite β]

private theorem continuousDeficit (A : Format X α) (t : α → K) :
    Continuous (fun q : Good H f τ => q.val.deficit H f τ A t) :=
  (continuous_const.sub (continuousOn_eval_real _ _ (fun _ h => h.toWeakLaw)).domRestrict).div_const _

private theorem add_unbotD {x y : WithBot ℝ} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (x+y).unbotD 0 = x.unbotD 0 + y.unbotD 0 := by
  cases x <;> cases y <;> simp_all [← WithBot.coe_add]

private theorem deficit_outer (hH : H.MetricLaw .trivial) {q} (hq : Compares q H f τ)
    (A : Format X α) (B : Format X β) {t : α → K} {u : β → K} (ht : t ≠ 0) (hu : u ≠ 0) :
    q.deficit H f τ (A.prod B) (outer t u) =
      q.deficit H f τ A t + q.deficit H f τ B u := by
  have ht' : f ∘ t ≠ 0 := fun h => ht (funext fun a =>
    f.injective ((congrFun h a).trans (map_zero f).symm))
  have hu' : f ∘ u ≠ 0 := fun h => hu (funext fun a =>
    f.injective ((congrFun h a).trans (map_zero f).symm))
  unfold deficit
  rw [show f ∘ outer t u = outer (f ∘ t) (f ∘ u) from funext fun _ => map_mul f _ _,
      τ.vec_outer]
  unfold outer
  rw [hH.prod, hq.prod,
      add_unbotD (hH.bot_iff.not.mpr ht) (hH.bot_iff.not.mpr hu),
      add_unbotD (τ.vec_eq_bot.not.mpr ht') (τ.vec_eq_bot.not.mpr hu'),
      add_unbotD (hq.bot_iff.not.mpr ht') (hq.bot_iff.not.mpr hu')]
  ring

private def send (g : X → X) (hg : Isometry g) (he : H.along g = H) (q : Good H f τ) :
    Good H f τ :=
  ⟨q.1.along g, by simpa only [he] using q.2.along hg⟩

private theorem represent {G : Type} (g : G → X → X) (hg : ∀ a, Isometry (g a))
    (he : ∀ a, H.along (g a) = H)
    (m : Mean (Good H f τ)) (hm : ∀ a F, Continuous F →
      m (F ∘ send (g a) (hg a) (he a)) = m F) :
    ∃ μ : ProbabilityMeasure (Price X L), LawCompares μ H f τ ∧
      Stationary μ (Set.range g) ∧
      ∀ {α} [Finite α] (A : Format X α) (t : α → K),
        (∫ q : Price X L, q.deficit H f τ A t ∂μ) =
          m (fun q => q.1.deficit H f τ A t) := by
  obtain ⟨ν,hν,hreg,hm'⟩ := m.exists_regular
  let μ : ProbabilityMeasure (Price X L) :=
    ⟨ν.map Subtype.val, (Measure.isProbabilityMeasure_map_iff
        continuous_subtype_val.measurable.aemeasurable).mpr inferInstance⟩
  have hv := continuous_subtype_val (p := fun q => Compares q H f τ)
  have hl : LawCompares μ H f τ := by
    refine .of_ae (.map_of_continuous hv) ?_
    exact (ae_map_iff hv.measurable.aemeasurable
      (isCompact_compares H f τ).measurableSet).mpr (Eventually.of_forall Subtype.prop)
  refine ⟨μ, hl, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    have hc : Continuous (send (f := f) (τ := τ) (g a) (hg a) (he a)) :=
      ((continuous_along (g a)).comp hv).subtype_mk _
    have hn := congrArg (Measure.map Subtype.val) (Mean.map_regular hm' hc (hm a))
    rw [Measure.map_map hv.measurable hc.measurable] at hn
    exact (Measure.map_map (continuous_along _).measurable hv.measurable).trans hn
  · intro α _ A t
    exact (integral_map hv.measurable.aemeasurable
      (hl.integrable_deficit A t).aestronglyMeasurable).trans
        (hm' _ (continuousDeficit A t))

end

variable [NumberField K] {H : Price X K}
variable {ι : Type} (v : ι → Place K) {L : ι → Type} [∀ i, Field (L i)]
variable (f : ∀ i, K →+* L i) (τ : ∀ i, Tariff (L i))

/-- The budget becomes the condition of nonpositive expectation on all excesses. -/
private def bill {α : Type} [Finite α] (s : Finset ι) (A : Format X α) (t : α → K)
    (q : ∀ i, Good H (f i) (τ i)) : ℝ :=
  (∑ i ∈ s, (v i).weight * (q i).val.deficit H (f i) (τ i) A t) - height t

private theorem billBound {α} [Finite α] (s : Finset ι) (A : Format X α) (t : α → K) :
    HasBound (bill (H := H) v f τ s A t) := by
  refine (isCompact_range ?_).isBounded
  exact (continuous_finsetSum _ (fun i _ => continuous_const.mul
    ((continuousDeficit A t).comp (continuous_apply i)))).sub continuous_const

/-- Witnesses for all finite sets, one tensor at a time.
Here `v,f,τ` are arbitrary; e.g., this works with the number
field itself (identity embeddings) as well as extensions. -/
@[expose] public def Witnesses (H : Price X K) (v : ι → Place K)
    {L : ι → Type} [∀ i, Field (L i)]
    (f : ∀ i, K →+* L i) (τ : ∀ i, Tariff (L i)) : Prop :=
  ∀ (s : Finset ι) {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
    ∃ q : ∀ i : s, Price X (L i), (∀ i, (q i).Compares H (f i) (τ i)) ∧
      (∑ i : s, (v i).weight * (q i).deficit H (f i) (τ i) A t) ≤ height t

variable {v f τ}

private theorem exists_good (hw : Witnesses H v f τ) (i) :
    Nonempty (Good H (f i) (τ i)) := by
  obtain ⟨q,hq,-⟩ := hw {i} .triv (fun _ : Unit => 1)
    (Function.ne_iff.mpr ⟨(),one_ne_zero⟩)
  exact ⟨⟨_, hq ⟨i, by simp⟩⟩⟩

private theorem bill_np (hw : Witnesses H v f τ) {α} [Finite α]
    (s : Finset ι) (A : Format X α) {t : α → K} (ht : t ≠ 0) :
    ∃ q, bill (H := H) v f τ s A t q ≤ 0 := by
  classical
  obtain ⟨q,hq,h⟩ := hw s A t ht
  let q' : ∀ i, Good H (f i) (τ i) := fun i =>
    if hi : i ∈ s then ⟨_, hq ⟨i,hi⟩⟩ else (exists_good hw i).some
  use q'
  rw [bill, sub_nonpos, ← Finset.sum_attach]
  simpa [q']

private theorem separate (hH : H.MetricLaw .trivial) (hw : Witnesses H v f τ) :
    ∃ m : Mean (∀ i, Good H (f i) (τ i)), ∀ {α} [Finite α] (s : Finset ι)
      (A : Format X α) (t : α → K), t ≠ 0 → m (bill v f τ s A t) ≤ 0 := by
  classical
  let P := fun F : (∀ i, Good H (f i) (τ i)) → ℝ =>
    F = 0 ∨ ∃ α, ∃ _ : Finite α, ∃ s A, ∃ t : α → K, t ≠ 0 ∧ F ≤ bill v f τ s A t
  refine (Mean.exists_nonpos P (.inl rfl) ?_ ?_).imp ?_
  case refine_3 =>
    intro m hm sα hsα s A t ht
    exact hm _ (.inr ⟨_, inferInstance, s, A, t, ht, le_rfl⟩) (billBound ..)
  · intro F G hF hG
    rcases hF with rfl | ⟨α,_,s,A,t,ht,hF⟩
    · simpa
    rcases hG with rfl | ⟨β,_,s',B,u,hu,hG⟩
    · simp only [Pi.zero_apply, add_zero]
      exact .inr ⟨_,inferInstance,s,A,t,ht,hF⟩
    refine .inr ⟨α × β, inferInstance, s ∪ s', A.prod B, outer t u, ?_, ?_⟩
    · obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
      obtain ⟨b,hb⟩ := Function.ne_iff.mp hu
      exact Function.ne_iff.mpr ⟨(a,b),mul_ne_zero ha hb⟩
    · intro q
      refine (add_le_add (hF q) (hG q)).trans ?_
      unfold bill
      simp_rw [height_outer ht hu, fun i => deficit_outer hH (q i).property A B ht hu,
        mul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm]
      exact add_le_add
        (tsub_le_tsub_right (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.subset_union_left
          (fun i _ _ => mul_nonneg (v i).weight_pos.le ((q i).property.deficit_nonneg A ht))) _)
        (tsub_le_tsub_right (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.subset_union_right
          (fun i _ _ => mul_nonneg (v i).weight_pos.le ((q i).property.deficit_nonneg B hu))) _)
  · rintro F (rfl | ⟨α,_,s,A,t,ht,hF⟩) c hc
    · exact hc (fun i => (exists_good hw i).some)
    · obtain ⟨q,h⟩ := bill_np hw s A ht
      exact ((hc q).trans (hF q)).trans h

/-- Separation yields stationary laws, in presence of a mean for
the (abstract) action. -/
public theorem Witnesses.stationary_laws (hw : Witnesses H v f τ)
    (hH : H.MetricLaw .trivial) {G : Type} [Add G] (g : G → X → X)
    (hg : ∀ a, Isometry (g a)) (he : ∀ a, H.along (g a) = H)
    (hgg : ∀ a b, g (a + b) = g b ∘ g a)
    (N : Mean G) (hN : ∀ F, HasBound F → ∀ a, N (fun b => F (a + b)) = N F) :
    ∃ μ, Laws H (Set.range g) v f τ μ := by
  obtain ⟨m,hm⟩ := separate hH hw
  let T (a) (q : ∀ i, Good H (f i) (τ i)) (i) := send (g a) (hg a) (he a) (q i)
  let k := fun a => m.map (T a)
  let M := N.bind k
  let k' := fun i a => (k a).map (fun q => q i)
  let m' := fun i => N.bind (k' i)
  have hi (i a) (F) (hc : Continuous F) :
      m' i (F ∘ send (g a) (hg a) (he a)) = m' i F := by
    have hb : HasBound F := (isCompact_range hc).isBounded
    refine Eq.trans ?_ (hN _ (hb.mean (k' i)) a)
    refine N.congr (fun b => m.congr (fun q => ?_))
    change F (T a (T b q) i) = F (T (a+b) q i)
    refine congrArg F (Subtype.ext ?_)
    dsimp only [T, send]
    rw [along_along, hgg]
  choose μ hl hs hrep using fun i => represent g hg he (m' i) (hi i)
  refine ⟨μ,hl,hs,?_⟩
  intro α _ A t ht s
  have hm' : M (bill v f τ s A t) ≤ 0 := by
    refine N.le_const ((billBound ..).mean k) (fun a => ?_)
    have e : H.eval A t = H.eval (A.map (g a)) t := by
      simpa only [along_eval] using congrArg (fun p => eval p A t) (he a).symm
    refine Eq.trans_le ?_ (hm s (A.map (g a)) t ht)
    refine m.congr (fun q => ?_)
    unfold bill deficit
    simp only [T, send, Mean.dirac_apply, along_eval, e]
  unfold bill at hm'
  rw [M.sub, M.const, sub_nonpos, M.sum] at hm'
  simp_rw [M.const_mul] at hm'
  simp_rw [hrep]
  exact hm'

public theorem Witnesses.laws (hw : Witnesses H v f τ)
    (hH : H.MetricLaw .trivial) : ∃ μ, Laws H ∅ v f τ μ := by
  obtain ⟨μ,h⟩ := hw.stationary_laws hH (fun _ : Unit => id)
    (fun _ => isometry_id) (fun _ => along_id H) (fun _ _ => rfl)
    (.dirac ()) (fun _ _ _ => rfl)
  exact ⟨μ,h.localLaw, fun _ _ hg => hg.elim, h.budget⟩

end OAI.NumberTheory.Langlands.Tensor.Price

namespace OAI.NumberTheory.Langlands.Tensor

open MeasureTheory

public theorem singleWitnessAPI : SingleWitnessAPI where
  singleWitness_iff := by
    intro K _ _ X _ _ H hH s
    constructor
    · intro h ι v hv hs c hc τ
      have hw : H.Witnesses v (fun _ => .id _) τ := fun z =>
        h (fun i : z => v i) (hv.comp Subtype.val_injective) (fun _ => hs _)
          (fun i => c i) (fun i => hc i)
      obtain ⟨μ,hl⟩ := hw.laws hH
      exact ⟨μ,hl.localLaw,hl.budget⟩
    · intro h ι _ v hv hs c hc τ α _ A t ht
      obtain ⟨μ,hl,hb⟩ := h v hv hs c hc
      have hq (i) : ∃ q, Price.Compares q H (.id _) (τ i) ∧
          q.deficit H (.id _) (τ i) A t ≤ ∫ q, Price.deficit q H (.id _) (τ i) A t ∂(μ i) := by
        obtain ⟨q,hq,h⟩ := exists_notMem_null_le_integral
          ((hl i).integrable_deficit A t) (hl i).ae
        exact ⟨q,not_not.mp hq,h⟩
      choose q hc h using hq
      exact ⟨q,hc,(Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (h i) (v i).weight_pos.le)).trans (hb A t ht Finset.univ)⟩

end OAI.NumberTheory.Langlands.Tensor
