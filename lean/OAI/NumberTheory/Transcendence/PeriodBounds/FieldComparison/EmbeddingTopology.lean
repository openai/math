module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import Mathlib.Algebra.AlgebraicCard

/-!
## Topology of sampled embeddings

On embeddings of the algebraic numbers: the topology of pointwise convergence
(even pointwise eventual equality; each coordinate has finite range).
Haar law as in ExactCosts.Sky.

Also: joint samples over this space; continuity and closed conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

namespace Sight

open TopologicalSpace

/-- Space of embeddings into the closure at the given place. -/
abbrev Air (v : RPlace) := qbar →+* completedAt v

/-- Joint samples. -/
abbrev Duo (v : RPlace) (t : ℝ) := Air v × Warm v t

-- Scoped as with the measure space.
scoped instance pointwise (F : Type) [Field F] [TopologicalSpace F] :
    TopologicalSpace (qbar →+* F) :=
  .induced (fun σ => ⇑σ) inferInstance

variable (v : RPlace)

lemma point_emb : IsEmbedding (fun σ : Air v => ⇑σ) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

lemma point_eval (x) : Continuous (fun σ : Air v => σ x) :=
  (continuous_apply _).comp (point_emb v).continuous

-- #EmbeddingLaw via eventual equality.
lemma through (j : Air v) : Continuous (drops j) := by
  refine ((point_emb v).continuous_iff.mpr (continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun g => tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g] with h e
  exact congrArg j e.symm

scoped instance : T2Space (Air v) := (point_emb v).t2Space

scoped instance : SecondCountableTopology (Air v) := by
  have : Countable qbar := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  exact (point_emb v).secondCountableTopology

open scoped Arith.Often in
scoped instance : CompactSpace (Air v) := by
  let j : Air v := showerBase _
  obtain ⟨e,h⟩ := drops_equivalence j
  exact Function.Surjective.compactSpace (through v j) (h ▸ e.surjective)

open scoped Arith.Often in
scoped instance : BorelSpace (Air v) := by
  let j : Air v := showerBase _
  obtain ⟨e,h⟩ := drops_equivalence j
  let e' := e.toEquiv.toHomeomorphOfContinuousClosed (h.symm ▸ through v j)
    ((show Continuous e.toEquiv from h.symm ▸ through v j).isClosedMap)
  exact e.symm.measurableEmbedding.borelSpace e'.symm.isInducing

open scoped Arith.Often in
lemma full (σ : Air v) : σ ∈ (sky qbar v).support := by
  rw [sky_qbar]
  let j : Air v := showerBase _
  obtain ⟨e,h⟩ := drops_equivalence j
  obtain ⟨g,rfl⟩ := (show Function.Surjective (drops j) from h ▸ e.surjective) σ
  rw [Measure.mem_support_iff_forall]
  intro S hS
  obtain ⟨V, sub, op, mem⟩ := mem_nhds_iff.mp hS
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [← (drops_preserving j).measure_preimage op.measurableSet.nullMeasurableSet]
  exact (op.preimage (through v j)).measure_pos _ ⟨g,mem⟩

variable {X : Type} [Finite X]

lemma stable (x : X → qbar) (σ : Air v) :
    ∀ᶠ τ : Air v in 𝓝 σ, τ ∘ x = σ ∘ x := by
  have c : Continuous (fun τ : Air v => τ ∘ x) := continuous_pi fun _ => point_eval ..
  have m := ((finite_draw (v:=v) x).sdiff (t := {σ ∘ x})).isClosed.isOpen_compl
  filter_upwards [(m.preimage c).mem_nhds (x:=σ) (fun h => h.2 rfl)] with τ h
  exact not_not.mp fun n => h ⟨Set.mem_range_self _,n⟩

lemma stable_one (x : qbar) (σ : Air v) :
    ∀ᶠ τ : Air v in 𝓝 σ, τ x = σ x :=
  (stable v (fun _ : Unit => x) σ).mono fun _ e => congrFun e ()

variable {v} {t : ℝ}

lemma continuous_draw {E : Type*} [TopologicalSpace E] (x : X → qbar)
    {f : (X → completedAt v) → Warm v t → E}
    (h : ∀ y, Continuous (f y)) :
    Continuous (fun d : Duo v t => f (d.1 ∘ x) d.2) := by
  rw [continuous_iff_continuousAt]
  intro d
  refine ((h (d.1 ∘ x)).comp continuous_snd).continuousAt.congr ?_
  filter_upwards [(continuous_fst.continuousAt (x:=d)).eventually (stable v x d.1)] with d' e
  exact congrArg (fun y => f y d'.2) e.symm

lemma continuous_trial [Nonempty X] (x : X → qbar) (L : Layout Plane X) :
    Continuous (fun d : Duo v t => d.2.log L (d.1 ∘ x)) :=
  continuous_draw x (Warm.continuous_log L)

lemma closed_perks (B : ConicProfile qbar) :
    IsClosed {d : Duo v t | PriceBounds B v d.1 d.2} := by
  refine isClosed_iff_clusterPt.mpr ?_
  intro d hd
  let l := 𝓝 d ⊓ 𝓟 {d' : Duo v t | PriceBounds B v d'.1 d'.2}
  have : l.NeBot := hd
  have hp : ∀ᶠ e in l, PriceBounds B v e.1 e.2 :=
    mem_inf_of_right (mem_principal_self _)
  have h₁ : Tendsto Prod.fst l (𝓝 d.1) :=
    continuous_fst.continuousAt.mono_left inf_le_left
  have h₂ {Y} [Finite Y] [Nonempty Y] (M : Layout Plane Y) y :
      Tendsto (fun d : Duo v t => d.2.ρ M y) l (𝓝 (d.2.ρ M y)) :=
    (Warm.continuous_ρ M continuous_snd continuous_const).continuousAt.mono_left inf_le_left
  constructor
  · intro X _ _ L x
    refine le_of_tendsto (h₂ L _) ?_
    filter_upwards [hp,h₁.eventually (stable v x d.1)] with e he eq
    rw [← eq]
    exact he.upper ..
  · intro X Y _ _ _ _ LX LY M y
    refine le_of_tendsto_of_tendsto (h₂ LX _) ((h₂ LY _).const_mul _) ?_
    filter_upwards [hp,h₁.eventually (stable v (Function.uncurry M) d.1)] with e he eq
    rw [← show M.map e.1 = M.map d.1 from Matrix.ext fun i j => congrFun eq (i,j)]
    exact he.kernel ..

end Sight

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
