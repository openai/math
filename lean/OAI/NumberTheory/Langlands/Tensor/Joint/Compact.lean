module

public import OAI.NumberTheory.Langlands.Tensor.Joint.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Products

/-! Compactness of pair space and continuity of loss. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


open Filter Topology

variable {X A : Type} [PseudoMetricSpace X] [Field A] {p : Nat.Primes}

theorem embedding : IsEmbedding (Pair.data : Pair X A p → _) :=
  ⟨⟨rfl⟩,fun _ _ h => Pair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

instance : T2Space (Pair X A p) := embedding.t2Space

theorem basic (s : Pair X A p) :
    ∃ τ : Tariff A, τ.abs = s.abv ∧ τ.scale = 1 ∧ τ.side = 0 ∧ s.price.MetricLaw τ := by
  obtain ⟨f,q,hq,a,b⟩ := s.realized
  rw [a,b]
  let v := (NormedField.toAbsoluteValue (Cp p)).comp f.injective
  have na : IsNonarchimedean v := by
    intro x y
    change ‖f (x+y)‖ ≤ max ‖f x‖ ‖f y‖
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  exact ⟨.finite v na 1 zero_lt_one,rfl,rfl,rfl,
    hq.over (Tariff.compatible_of_abs rfl rfl (fun _ => rfl))⟩

theorem continuous_loss [SMul ℝ X] (H : Price X A) {r} (hr : 0 < r)
    {α : Type} [Finite α] (F : Format X α) {t} (ht : t ≠ 0) :
    Continuous (loss H r F t : Pair X A p → ℝ) := by
  let G := F.map (r⁻¹ • ·)
  have hc : Continuous (fun s : Pair X A p => s.price.eval G t) :=
    (Price.continuous_eval G t).comp embedding.continuous.snd
  unfold loss
  simp_rw [Price.real_rescale _ hr]
  apply continuous_const.sub
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨τ,_,_,_,h⟩ := basic s
  exact (continuousAt_unbotD _ ((h.bot_iff ..).not.mpr ht)).comp (f := fun s : Pair X A p => s.price.eval G t)
    hc.continuousAt

section Limit

variable [CharZero A] [IsAlgClosure ℚ A]

private theorem embedding_limit {I : Type} (u : Ultrafilter I) (f : I → A →+* Cp p) :
    ∃ g : A →+* Cp p, ∀ x, ∀ᶠ i in (u : Filter I), f i x = g x := by
  have single (x : A) : ∃ y, ∀ᶠ i in (u : Filter I), f i x = y := by
    let K := IntermediateField.adjoin ℚ {x}
    have : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have all : (⋃ j ∈ Set.univ, {i | f i x = (j : K →ₐ[ℚ] Cp p) x'}) ∈ u := by
      apply mem_of_superset univ_mem
      exact fun i _ => Set.mem_iUnion₂.mpr
        ⟨(f i).toRatAlgHom.comp K.val,Set.mem_univ _,rfl⟩
    obtain ⟨_,_,h⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.toFinite _)).mp all
    exact ⟨_,h⟩
  choose g eq using single
  let hom : A →+* Cp p :=
    { toFun := g
      map_zero' := by obtain ⟨i,h⟩ := (eq 0).exists; rw [← h,map_zero]
      map_one' := by obtain ⟨i,h⟩ := (eq 1).exists; rw [← h,map_one]
      map_mul' := by
        intro x y
        obtain ⟨i,h,a,b⟩ := ((eq (x*y)).and ((eq x).and (eq y))).exists
        rw [← h,← a,← b,map_mul]
      map_add' := by
        intro x y
        obtain ⟨i,h,a,b⟩ := ((eq (x+y)).and ((eq x).and (eq y))).exists
        rw [← h,← a,← b,map_add] }
  exact ⟨hom,eq⟩

instance : CompactSpace (Pair X A p) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_⟩
  intro u _
  choose f Q law abv price using (Pair.realized (X := X) (A := A) (p := p))
  obtain ⟨g,eq⟩ := embedding_limit u f
  obtain ⟨q,hq,lim⟩ := (Price.isCompact_metricLaw X (unit p)).ultrafilter_le_nhds
    (u.map Q) (le_principal_iff.mpr (show _ ∈ u from
      (Eventually.of_forall law : ∀ᶠ s in (u : Filter (Pair X A p)), (Q s).MetricLaw (unit p))))
  change Tendsto Q (u : Filter (Pair X A p)) (𝓝 q) at lim
  let s : Pair X A p := ⟨_, _, g,q,hq,rfl,rfl⟩
  refine ⟨s,Set.mem_univ _,?_⟩
  apply tendsto_id'.mp
  rw [embedding.isInducing.tendsto_nhds_iff]
  apply Tendsto.prodMk_nhds
  · change Tendsto Pair.abv (u : Filter (Pair X A p)) (𝓝 (fun x => ‖g x‖))
    refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ((eq x).mono ?_)
    intro i h
    simp only [abv i,h]
  · change Tendsto Pair.price (u : Filter (Pair X A p)) (𝓝 (q.over g))
    apply Price.tendsto_iff.mpr
    intro α _ F t
    rw [Price.over_eval]
    apply (Price.tendsto_eval lim _ _).congr'
    filter_upwards [eventually_all.mpr (fun a => eq (t a))] with i h
    rw [price i, Price.over_eval, show f i ∘ t = g ∘ t from funext h]

end Limit

end OAI.NumberTheory.Langlands.Tensor.Joint
