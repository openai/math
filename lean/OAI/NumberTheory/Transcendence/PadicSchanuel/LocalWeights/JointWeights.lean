module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointExistence
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphism
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.DyadicPairing
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
# Extending finite-place weights to p-adic complex numbers

Use agreement on the algebraic numbers and their density in the
completed algebraic closure of ℚₚ. An ultralimit extends the
finite-place weights from number fields to the completion.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open Places MixedTate.Obstruction.Relay IntermediateField

abbrev Index := Finset alpha
abbrev filterU : Ultrafilter Index := Ultrafilter.of atTop
abbrev slack (i : Index) : ℝ := 1 / (i.card + 1)

variable {p : ℕ} [Fact p.Prime]

abbrev ComplexPadicEquiv (p : ℕ) [Fact p.Prime] := ℂ ≃ₐ[ℚ] ℂ_[p]

def Extend (K : Subfield ℂ) :=
  ∀ f : K →+* ℂ, ∃ σ : Arch, ∀ z : K, σ z = f z

lemma field_of (s : Set ℂ) (hs : s.Finite) (ha : s ⊆ alpha) :
    ∃ K : Subfield ℂ, NumberField K ∧ s ⊆ K ∧ Extend K := by
  have : Fintype s := hs.fintype
  have alg (z : ℂ) (hz : z ∈ s) : IsIntegral ℚ z :=
    (mem_algebraicClosure_iff.mp (ha hz)).isIntegral
  let K := (adjoin ℚ s).toSubfield
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin alg
  exact ⟨K,.mk,subset_adjoin .., fun f => Fields.exists_extend_adjoin hs f.toRatAlgHom⟩

abbrev Grows (k : Index → Subfield ℂ) :=
  ∀ (i : Index), ∀ z : alpha, z ∈ i → (z : ℂ) ∈ k i

lemma grow (s : Set ℂ) (hs : s.Finite) (ha : s ⊆ alpha) :
    ∃ k : Index → Subfield ℂ, (∀ i, NumberField (k i)) ∧ Grows k ∧
      (∀ i, s ⊆ k i) ∧ ∀ i, Extend (k i) := by
  choose k kn inc ext using fun i : Index =>
    field_of _ (hs.union (i.finite_toSet.image Subtype.val)) (Set.union_subset ha
      (by rintro _ ⟨z,_,rfl⟩; exact z.property))
  exact ⟨k,kn,fun i z hz => inc i (.inr ⟨_,hz,rfl⟩),
    fun i _ h => inc i (.inl h),ext⟩

lemma slack_lim : Tendsto slack filterU (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_card_atTop_atTop).mono_left
    (Ultrafilter.of_le _)

lemma here (z : alpha) : ∀ᶠ i in (filterU : Filter Index), z ∈ i :=
  Ultrafilter.of_le _ (eventually_finset_mem_atTop z)

abbrev Matches [NumberField K] (c : FinPlace K) (σ : ComplexPadicEquiv p) :=
  ∀ z : K, c.abv z = ‖σ z‖

lemma matched [NumberField K] (e : ComplexPadicEquiv p) (ext : Extend K) (c : PPlace K p) :
    ∃ σ : ComplexPadicEquiv p, Matches c.val σ := by
  let f := (algebraMap _ ℂ_[p]).comp c.embedding
  obtain ⟨τ,h⟩ := ext (e.symm.toRingEquiv.toRingHom.comp f)
  refine ⟨τ.trans e, fun z => ?_⟩
  simp [h,f]

abbrev Converges (s : Index → ComplexPadicEquiv p) (σ : ComplexPadicEquiv p) :=
  ∀ z ∈ alpha, ∀ᶠ i in filterU, s i z = σ z

lemma both_lim (e : ComplexPadicEquiv p) (s : Index → ComplexPadicEquiv p) : ∃ σ, Converges s σ := by
  let g i := galRes ((s i).trans e.symm)
  obtain ⟨τ,h⟩ := galRes_surjective (filterU.map g).lim
  have lim : Tendsto g filterU (𝓝 (galRes τ)) := by
    rw [h]
    exact (filterU.map g).le_nhds_lim
  refine ⟨τ.trans e, fun z hz => ?_⟩
  filter_upwards [tendsto_krull_iff.mp lim ⟨z,hz⟩ (Algebra.IsAlgebraic.isAlgebraic _)]
    with i hi
  simpa [g] using congrArg e (congrArg Subtype.val hi)

/-- Approximate at index i with a closest candidate from the finite set. -/
lemma approximate {k : Index → Subfield ℂ} (inc : Grows k)
    {s : Index → ComplexPadicEquiv p} {σ : ComplexPadicEquiv p} (lim : Converges s σ) (a : ℂ_[p]) :
    ∃ y : ∀ i, k i, Tendsto (fun i => s i (y i)) filterU (𝓝 a) := by
  have each (i : Index) : ∃ y : k i, ∀ z : alpha, z ∈ i →
      dist (s i y) a ≤ dist (s i z) a := by
    rcases i.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,by simp⟩
    obtain ⟨z,hz,best⟩ := i.exists_min_image (fun z => dist (s i z) a) ne
    exact ⟨⟨_,inc i z hz⟩,best⟩
  choose y hy using each
  refine ⟨y, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have dense : DenseRange (fun z : alpha => σ z) :=
    Local.denseRange_qbar_cp (σ.toRingEquiv.toRingHom.comp alpha.subtype)
  obtain ⟨z,hz⟩ := dense.exists_dist_lt a he
  filter_upwards [here z,lim _ z.property] with i hi e
  exact (hy i z hi).trans_lt (by rwa [e,dist_comm])

abbrev Quote [NumberField K] (c : FinPlace K) :=
  letI := placeNorm c; NonarchimedeanPrice K 1

lemma clearing_house {k : Index → Subfield ℂ} [∀ i, NumberField (k i)] (inc : Grows k)
    {s : Index → ComplexPadicEquiv p} {σ : ComplexPadicEquiv p} (lim : Converges s σ)
    {c : ∀ i, FinPlace (k i)} (fit : ∀ i, Matches (c i) (s i))
    {P : ∀ i, Quote (c i)} (save : ∀ i, HasColdPriceBound v (c i) (P i)) :
    ∃ Q, AdmissiblePadicPrice Q v σ ∧ ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
      (x : X → ℂ) (y : ∀ i, X → k i),
      (∀ j, x j ∈ alpha) → (∀ i, (k i).subtype ∘ y i = x) →
      Tendsto (fun i => letI := placeNorm (c i); (P i).ρ L (y i)) filterU (𝓝 (Q.ρ L (σ ∘ x))) := by
  let : ∀ i, UltrametricAbsoluteValue (k i) := fun i => placeNorm (c i)
  let f i := (s i).toRingEquiv.toRingHom.comp (k i).subtype
  let m : UltralimitPriceModel ℂ_[p] (fun i => k i) filterU := {
    R a x := Tendsto (fun i => f i (x i)) filterU (𝓝 a)
    total := approximate inc lim
    zero := by simp
    one := by simp
    neg h := by simpa using h.neg
    add h g := by simpa using h.add g
    mul h g := by simpa using h.mul g
    norm h := h.norm.congr (fun i => (fit i _).symm) }
  have read {X : Type} (x : X → ℂ) (hx : ∀ j, x j ∈ alpha)
      (y : ∀ i, X → k i)
      (hy : ∀ᶠ i in filterU, (k i).subtype ∘ y i = x) : m.Vec (σ ∘ x) y := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [lim _ (hx j),hy] with i e h
    exact ((congrArg (s i) (congrFun h j)).trans e).symm
  refine ⟨m.price P, ⟨?_⟩, fun L x y hx hy => m.price_lim P L (read x hx y (.of_forall hy))⟩
  intro X _ _ L x hx
  let y (i) j : k i := if h : x j ∈ k i then ⟨_,h⟩ else 0
  have hy : ∀ᶠ i in filterU, (k i).subtype ∘ y i = x := by
    filter_upwards [eventually_all.mpr (fun j => here ⟨_,hx j⟩)] with i hi
    funext j; simp [y,show x j ∈ k i from inc i _ (hi j)]
  have h := read x hx y hy
  rw [Real.rpow_one]
  refine le_of_tendsto_of_tendsto (m.price_lim P L h) ((m.eu h).const_mul _) ?_
  filter_upwards [hy] with i hi
  simpa only [cold,hi] using save i L (y i)

public theorem bootstrap [Gauge.ScalarCover.{0}] (relay : Principle)
    (e : ℂ ≃ₐ[ℚ] ℂ_[p]) (hv : Seed v) : PadicProfilePrices p v := by
  refine ⟨hv.toTightConic, fun σ => ?_, ?_⟩
  · obtain ⟨k,kn,inc,_⟩ := grow ∅ Set.finite_empty (Set.empty_subset _)
    let f i := σ.toRingEquiv.toRingHom.comp (k i).subtype
    let c i := (PPlace.ofHom p (f i)).val
    choose P save using fun i => available relay hv (c i)
    obtain ⟨Q,hQ,_⟩ := clearing_house inc (s := fun _ => σ) (σ := σ)
      (fun _ _ => .of_forall fun _ => rfl) (fun i => PPlace.abv_ofHom p (f i)) save
    exact ⟨Q,hQ⟩
  intro X _ _ L L' r hm x hx ints
  obtain ⟨k,kn,inc,lies,ext⟩ := grow _ (Set.finite_range x)
    (by rintro _ ⟨j,rfl⟩; exact integral_mem (ints j))
  let y (i) j : k i := ⟨_,lies i ⟨j,rfl⟩⟩
  have hy (i) : NonzeroIntegral (y i) :=
    ⟨fun h => hx (funext fun j => congrArg Subtype.val (congrFun h j)),
      fun j => isIntegral_algebraMap_iff.mp (ints j)⟩
  obtain ⟨τ,ha⟩ := ArchimedeanNormBound.at_max (hy ∅).ne
  let a := Real.log (eu (τ ∘ x))
  have bill (i) : ArchimedeanNormBound (y i) a := ha
  have each (i) : ∃ (s : ComplexPadicEquiv p) (c : FinPlace (k i)) (P : Quote c),
      Matches c s ∧ HasColdPriceBound v c P ∧
      letI := placeNorm c; due v L L' x (r - slack i) ≤ P.log L (y i) + a := by
    obtain ⟨c,hc,P,save,h⟩ := exists_price_of_bridge relay hv ⟨p,Fact.out⟩ hm (hy i) (bill i)
      (sub_lt_self r (show 0 < slack i by unfold slack; positivity))
    obtain ⟨s,hs⟩ := matched e (ext i) ⟨c,congrArg Subtype.val hc⟩
    exact ⟨s,c,P,hs,save,h⟩
  choose s c P fit save due_le using each
  obtain ⟨σ,lim⟩ := both_lim e s
  obtain ⟨Q,hQ,conv⟩ := clearing_house inc lim fit save
  refine ⟨σ,Q,τ,hQ,?_⟩
  have ne : σ ∘ x ≠ 0 := by simpa [funext_iff] using hx
  have h := (conv L x y (fun j => integral_mem (ints j)) (fun _ => rfl)).log (Q.pos L ne).ne'
  have l : Tendsto (fun i => due v L L' x (r - slack i)) filterU (𝓝 (due v L L' x r)) := by
    simpa [due] using (slack_lim.const_sub r).const_add (2 * ice v L' x - ice v L x)
  exact le_of_tendsto_of_tendsto' l (h.add_const a) due_le

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel Arith

public theorem JointArchimedeanPadicPrices.exists_of_heightObstruction (src : TensorHeight.HeightObstruction) (pay : ThermalPrice.BridgeBound)
    [Gauge.ScalarCover.{0}] (relay : MixedTate.Obstruction.Relay.Principle)
    (worlds : ComplexPadicIsomorphism) : JointArchimedeanPadicPrices := by
  intro p _
  obtain ⟨v,h⟩ := Places.Coupling.seed src pay
  exact ⟨v,h,bootstrap relay (worlds p).some h⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
