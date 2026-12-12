module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ImplicitFunctions
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DifferentialSpan

/-!
# The comparison graph and its local isolation

Defines Φ. Translates the isolation notion into isolation inside the
algebraic locus of a graph point. Also some reductions to equations over
the rational numbers on a larger tuple.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter Topology

namespace Panel

open scoped Classical

variable (P : Panel) {U : Type}

/-- Ambient coordinates for the graph, with ordinary variables indexed by U. -/
abbrev Space (U : Type) := P.Vars U → ℂ

def ords (z : P.Space U) (i : U) : ℂ := z (.inl i)
def bases (z : P.Space U) : P.Base := fun i b => z (.inr (.inl ⟨i, b⟩))
def sigma (z : P.Space U) : P.Target :=
  fun i => Matrix.of fun j k => z (.inr (.inr ⟨i, j, k⟩))

/-- Φ as in §17: the matrix variable in the frame given by comparison.
Used when the base coordinates are in the domain. -/
def phi (z : P.Space U) : P.Target :=
  fun i => ((P.chart i).comparison (P.bases z i))⁻¹ * P.sigma z i

def graph (U : Type) : Set (P.Space U) :=
  {z | P.bases z ∈ P.dom ∧ ∀ i, P.sigma z i = (P.chart i).comparison (P.bases z i)}

variable (u : U → ℂ) (x : P.Base)

lemma ords_graphPoint : P.ords (P.graphPoint u x) = u := rfl

lemma bases_graphPoint : P.bases (P.graphPoint u x) = x := rfl

lemma graphPoint_mem (hx : x ∈ P.dom) : P.graphPoint u x ∈ P.graph U :=
  ⟨hx, fun _ => rfl⟩

variable {z : P.Space U}

lemma graphPoint_eq (hz : z ∈ P.graph U) : P.graphPoint (P.ords z) (P.bases z) = z := by
  apply funext
  rintro (a | b | ⟨i, j, k⟩)
  · rfl
  · rfl
  · exact congrArg (fun M => M j k) (hz.2 i).symm

lemma graphPoint_range :
    range (P.graphPoint u x) = range u ∪ P.inputs x ∪ P.outputs x := by
  apply Subset.antisymm
  · rw [range_subset_iff]
    rintro (a | b | ⟨i, j, k⟩)
    · exact Or.inl (Or.inl (mem_range_self a))
    · exact Or.inl (Or.inr (mem_range_self b))
    · exact Or.inr (P.mem_outputs x i j k)
  · rw [union_subset_iff, union_subset_iff, range_subset_iff, inputs_subset, outputs_subset]
    exact ⟨⟨fun a => ⟨.inl a, rfl⟩, fun i b => ⟨.inr (.inl ⟨i, b⟩), rfl⟩⟩,
      fun i j k => ⟨.inr (.inr ⟨i, j, k⟩), rfl⟩⟩

lemma mem_graph_iff_phi (h : ∀ i, (P.chart i).Horizontal) (hz : P.bases z ∈ P.dom) :
    z ∈ P.graph U ↔ P.phi z = 1 := by
  rw [graph, Set.mem_ofPred_eq, and_iff_right hz, funext_iff]
  refine forall_congr' fun i => ?_
  unfold phi
  rw [Pi.one_apply]
  have u := isUnit_iff_ne_zero.mpr ((h i).det _ (hz i))
  constructor
  · intro e
    rw [e, Matrix.nonsing_inv_mul _ u]
  · intro e
    rw [← Matrix.one_mul (P.sigma z i), ← Matrix.mul_nonsing_inv _ u,
      Matrix.mul_assoc, e, Matrix.mul_one]

lemma continuous_proj : Continuous (fun z : P.Space U => (P.ords z, P.bases z)) := by
  unfold ords bases
  fun_prop

lemma continuous_graphPoint (h : ∀ i, (P.chart i).Horizontal) (hx : x ∈ P.dom) :
    ContinuousWithinAt (fun v => P.graphPoint v.1 v.2) {v | v.2 ∈ P.dom} (u, x) := by
  rw [continuousWithinAt_pi]
  rintro (a | ⟨i, b⟩ | ⟨i, j, k⟩)
  · change ContinuousWithinAt (fun v : (U → ℂ) × P.Base => v.1 a) _ _
    fun_prop
  · change ContinuousWithinAt (fun v : (U → ℂ) × P.Base => v.2 i b) _ _
    fun_prop
  · obtain ⟨_, d, _⟩ := (h i).deriv _ (hx i) j k
    let f (v : (U → ℂ) × P.Base) := v.2 i
    have hf : ContinuousWithinAt f {v | v.2 ∈ P.dom} (u, x) := by unfold f; fun_prop
    exact ContinuousWithinAt.comp (f := f) (x := (u, x)) d.continuousWithinAt hf (fun _ hy => hy i)

end Panel

open MvPolynomial

variable {ι κ : Type} {K L : CF} {x y : ι → ℂ}

private lemma parameters_eventually (p : MvPolynomial ι K) :
    ∀ᶠ s : Finset K in atTop,
      ∃ q : MvPolynomial (ι ⊕ ↑s) L, ∀ z : ι → ℂ,
        aeval (Sum.elim z (fun j : s => j.val.val)) q = aeval z p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_finset_mem_atTop a] with s h
    exact ⟨X (.inr ⟨a, h⟩), fun z => by rw [aeval_X, aeval_C]; rfl⟩
  | add a b ha hb =>
    filter_upwards [ha, hb] with _ ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun z => by rw [map_add, hp, hq, map_add]⟩
  | mul_X a i ha =>
    filter_upwards [ha] with _ ⟨p, hp⟩
    exact ⟨p * X (.inl i), fun z => by rw [map_mul, hp, map_mul, aeval_X, aeval_X]; rfl⟩

lemma algLocus_bind (hy : y ∈ algLocus K x) (f : κ → MvPolynomial ι K) :
    (aeval y ∘ f) ∈ algLocus K (aeval x ∘ f) := by
  intro p
  simpa only [aeval_bind₁, Function.comp_def] using hy (bind₁ f p)

lemma algLocus_params (hy : y ∈ algLocus K x) {c : κ → ℂ} (hc : ∀ j, c j ∈ K) :
    Sum.elim y c ∈ algLocus K (Sum.elim x c) := by
  let f : ι ⊕ κ → MvPolynomial ι K := Sum.elim X fun j => C ⟨c j, hc j⟩
  have h (z : ι → ℂ) : aeval z ∘ f = Sum.elim z c := by
    apply funext
    rintro (i|j)
    · exact aeval_X _ _
    · exact aeval_C _ _
  simpa only [h] using algLocus_bind hy f

lemma algLocus_freeze (i : ι) (ha : IsAlgebraic K (x i)) :
    ∀ᶠ y in 𝓝 x, y ∈ algLocus K x → y i = x i := by
  obtain ⟨p, hn, he⟩ := ha
  let q : MvPolynomial ι K := Polynomial.aeval (X i) p
  have h (z : ι → ℂ) : aeval z q = Polynomial.aeval (z i) p := by
    unfold q
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hc : IsClosed (p.rootSet ℂ \ {x i}) := ((p.rootSet_finite _).sdiff).isClosed
  have : ∀ᶠ w in 𝓝 (x i), w ∉ p.rootSet ℂ \ {x i} := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [((continuous_apply i).tendsto x).eventually this] with y hy
  intro mem
  have hv : y i ∈ p.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne hn, ← h]
    exact mem q ((h x).trans he)
  exact by_contra fun ne => hy ⟨hv, ne⟩

lemma algLocus_self (K : CF) (x : ι → ℂ) : x ∈ algLocus K x := fun _ => id

lemma algLocus_trans (hy : y ∈ algLocus K x) {z} (hz : z ∈ algLocus K y) :
    z ∈ algLocus K x := fun p h => hz p (hy p h)

lemma algLocus_comp (hy : y ∈ algLocus K x) (r : κ → ι) :
    y ∘ r ∈ algLocus K (x ∘ r) := by
  intro p
  simpa only [aeval_rename] using hy (rename r p)

lemma algLocus_anti (h : K ≤ L) : algLocus L x ⊆ algLocus K x := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq fun _ => rfl
  intro y hy p
  simpa only [aeval_map_algebraMap] using hy (MvPolynomial.map (algebraMap K L) p)

lemma algLocus_finite [Finite ι] (K : CF) (x : ι → ℂ) :
    ∃ s : Finset (MvPolynomial ι K),
      ∀ y, y ∈ algLocus K x ↔ ∀ p ∈ s, aeval y p = 0 := by
  let I (z : ι → ℂ) : Ideal (MvPolynomial ι K) := RingHom.ker (aeval z)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I x)
  refine ⟨s, fun y => ?_⟩
  change I x ≤ I y ↔ _
  rw [← hs, Submodule.span_le]
  rfl

/-- Replace the parameter field for a locus by a finite tuple of parameters:
the locus is a fiber of an absolute locus. -/
lemma algLocus_params_iff [Finite ι] (K : CF) (x : ι → ℂ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ), (∀ j, c j ∈ K) ∧
      ∀ y, Sum.elim y c ∈ algLocus ⊥ (Sum.elim x c) ↔ y ∈ algLocus K x := by
  classical
  obtain ⟨t, ht⟩ := algLocus_finite K x
  obtain ⟨s, hs⟩ := (eventually_all.mpr fun p : t => parameters_eventually (L := ⊥) p.val).exists
  let c (j : s) := j.val.val
  have hc (j) : c j ∈ K := j.val.property
  refine ⟨s, inferInstance, c, hc, fun y => ⟨fun h => ?_, fun h =>
    algLocus_anti bot_le (algLocus_params h hc)⟩⟩
  refine (ht y).mpr fun p hp => ?_
  obtain ⟨q, hq⟩ := hs ⟨p, hp⟩
  exact (hq y).symm.trans (h q ((hq x).trans ((ht x).mp (algLocus_self _ _) p hp)))

namespace Panel

variable (P : Panel) {U : Type}

/-- Isolation on graph within algebraic locus. -/
def Tight (K : CF) (z : P.Space U) : Prop :=
  z ∈ P.graph U ∧
    ∀ᶠ y in 𝓝 z, y ∈ algLocus K z → y ∈ P.graph U → y = z

lemma isolated_iff_tight [Finite U] (hh : ∀ i, (P.chart i).Horizontal)
    (K : CF) (u : U → ℂ) (x : P.Base) :
    P.Isolated K u x ↔ P.Tight K (P.graphPoint u x) := by
  constructor
  · rintro ⟨_, ⟨hx, h⟩, hi⟩
    refine ⟨P.graphPoint_mem u x hx, ?_⟩
    filter_upwards [(P.continuous_proj.tendsto (P.graphPoint u x)).eventually hi] with y hy
    intro hl hg
    obtain ⟨a, b⟩ := Prod.mk.inj (hy ⟨hg.1, fun p hp => by
      rw [P.graphPoint_eq hg]; exact hl p (h p hp)⟩)
    rw [← a, ← b, P.graphPoint_eq hg]
  · rintro ⟨⟨hx, _⟩, hi⟩
    obtain ⟨t, ht⟩ := algLocus_finite K (P.graphPoint u x)
    refine ⟨t, ⟨hx, (ht _).mp (algLocus_self _ _)⟩, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp
      ((P.continuous_graphPoint u x hh hx).tendsto.eventually hi)] with v hv
    rintro ⟨hd, he⟩
    exact congrArg (fun z => (P.ords z, P.bases z))
      (hv hd ((ht _).mpr he) (P.graphPoint_mem _ _ hd))

lemma bases_eventually (hh : ∀ i, (P.chart i).Horizontal) {z : P.Space U}
    (hz : P.bases z ∈ P.dom) :
    ∀ᶠ y in 𝓝 z, y ∈ algLocus qbar z → P.bases y ∈ P.dom := by
  have H (i : P.I) :
      ∀ᶠ y in 𝓝 z, y ∈ algLocus qbar z → P.bases y i ∈ (P.chart i).dom := by
    have c : Continuous (fun y : P.Space U => P.bases y i) := by unfold bases; fun_prop
    have e := (c.tendsto z).eventually (eventually_nhdsWithin_iff.mp
      (eventually_mem_set.mpr ((hh i).local_dom _ (hz i))))
    exact e.mono fun _ h hl => h (algLocus_comp hl (fun b => .inr (.inl ⟨i, b⟩)))
  exact (eventually_all.mpr H).mono fun y hy hl i => hy i hl

open Fields KaehlerDifferential

/-- All coordinate differentials in W modulo parameters. -/
def Full (K : CF) (z : P.Space U) : Prop :=
  ∀ j, D ℚ ℂ (z j) ∈ dSpan ℚ (K : Set ℂ) ⊔ P.discrepancySpan (P.bases z)

lemma full_graphPoint_iff (K : CF) (u : U → ℂ) (x : P.Base) :
    P.Full K (P.graphPoint u x) ↔
      dSpan ℚ (K : Set ℂ) ⊔ dSpan ℚ (range (P.graphPoint u x)) =
        dSpan ℚ (K : Set ℂ) ⊔ P.discrepancySpan x := by
  constructor
  · intro h
    refine le_antisymm (sup_le le_sup_left (dSpan_le.mpr ?_)) ?_
    · rintro _ ⟨j, rfl⟩
      exact h j
    · rw [graphPoint_range, union_assoc]
      exact sup_le_sup_left ((P.discrepancySpan_le_dSpan x).trans (dSpan_mono subset_union_right)) _
  · intro h j
    rw [bases_graphPoint, ← h]
    exact Submodule.mem_sup_right (D_mem_dSpan (mem_range_self j))

end Panel
end OAI.NumberTheory.Transcendence.IteratedPeriods
