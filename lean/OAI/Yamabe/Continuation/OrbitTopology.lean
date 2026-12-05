module
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Closeds

namespace OAI

/-!
# Orbit-quotient topology

Elementary facts about orbit quotient maps with finite stabilizers, as a
prelude to an Alexander–Spanier cohomological descent lemma.
-/

public section

open Set Function Topology TopologicalSpace

namespace Yamabe.Continuation.RationalCohomology.Orbit

variable {G H E B : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [TopologicalSpace E] [TopologicalSpace B]

/-- A topological orbit quotient map with finite stabilizers. -/
structure AlmostFreeQuotient (G : Type*) [Group G] [MulAction G E] (p : E → B) : Prop where
  quotient : IsQuotientMap p
  rel : ∀ x y, p x = p y ↔ ∃ g : G, g • y = x
  finite : ∀ x : E, ({g : G | g • x = x} : Set G).Finite

namespace AlmostFreeQuotient

variable [MulAction G E] {p : E → B}

omit [TopologicalSpace G] in
theorem fiber (h : AlmostFreeQuotient G p) (x : E) :
    p ⁻¹' {p x} = range (fun g : G => g • x) :=
  Set.ext fun y => h.rel y x

variable [ContinuousSMul G E] [CompactSpace G]

theorem compact_fiber (h : AlmostFreeQuotient G p) (b : B) : IsCompact (p ⁻¹' {b}) := by
  obtain ⟨x, rfl⟩ := h.quotient.surjective b
  rw [h.fiber]
  exact isCompact_range (by fun_prop)

/-- The map sending a point to its fiber. -/
private def fibers (h : AlmostFreeQuotient G p) (b : B) : NonemptyCompacts E :=
  ⟨⟨p ⁻¹' {b}, h.compact_fiber b⟩, h.quotient.surjective b⟩

private lemma fiber_ext (h : AlmostFreeQuotient G p) (b : B) : (h.fibers b : Set E) = p ⁻¹' {b} := rfl

private lemma continuous_fibers (h : AlmostFreeQuotient G p) : Continuous h.fibers := by
  apply h.quotient.continuous_iff.mpr
  have : h.fibers ∘ p = fun x =>
      (⊤ : NonemptyCompacts G).map (fun g => g • x) (by fun_prop) := by
    funext x
    apply SetLike.coe_injective
    rw [comp_apply, h.fiber_ext, h.fiber, NonemptyCompacts.coe_map, NonemptyCompacts.coe_top, image_univ]
  rw [this]
  exact continuous_const.nonemptyCompacts_map' (by fun_prop)

private lemma embedding_fibers (h : AlmostFreeQuotient G p) : IsEmbedding h.fibers := by
  refine ⟨⟨?_⟩, ?_⟩
  · ext U
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      refine ⟨_, NonemptyCompacts.isOpen_subsets_of_isOpen (hU.preimage h.quotient.continuous), ?_⟩
      ext b
      change p ⁻¹' {b} ⊆ p ⁻¹' U ↔ _
      rw [preimage_subset_preimage_iff (singleton_subset_iff.mpr (h.quotient.surjective b))]
      exact singleton_subset_iff
    · rintro ⟨_, hv, rfl⟩
      exact hv.preimage h.continuous_fibers
  · intro b b' hbb
    have : p ⁻¹' {b} = p ⁻¹' {b'} := congrArg SetLike.coe hbb
    obtain ⟨x, hx⟩ := h.quotient.surjective b
    exact hx.symm.trans (show x ∈ p ⁻¹' {b'} by rw [← this]; exact hx)

/-- The quotient inherits metrizability. -/
theorem metrizable (h : AlmostFreeQuotient G p) [MetrizableSpace E] : MetrizableSpace B := by
  let : MetricSpace E := metrizableSpaceMetric E
  exact h.embedding_fibers.metrizableSpace

theorem isClosedMap (h : AlmostFreeQuotient G p) : IsClosedMap p := by
  intro F hF
  have : p '' F = h.fibers ⁻¹' {K | ((K : Set E) ∩ F).Nonempty} := by
    ext b
    change (∃ x, x ∈ F ∧ p x = b) ↔ ∃ x, p x = b ∧ x ∈ F
    exact exists_congr fun _ => and_comm
  rw [this]
  exact (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hF).preimage h.continuous_fibers

end AlmostFreeQuotient

universe u

/-- A product orbit quotient factors as iterated orbit quotients by each group. -/
theorem AlmostFreeQuotient.factor {E : Type u} [TopologicalSpace E]
    [MulAction (G × H) E] [ContinuousSMul (G × H) E] {p : E → B} (hp : AlmostFreeQuotient (G × H) p) :
    ∃ (_ : MulAction G E) (F : Type u) (_ : TopologicalSpace F) (_ : MulAction H F)
      (q : E → F) (r : F → B),
      ContinuousSMul G E ∧ ContinuousSMul H F ∧ AlmostFreeQuotient G q ∧ AlmostFreeQuotient H r ∧ r ∘ q = p := by
  let : MulAction G E := MulAction.compHom E (MonoidHom.inl G H)
  have : ContinuousSMul G E := by
    constructor
    change Continuous fun x : G × E => ((x.1, 1) : G × H) • x.2
    fun_prop
  let F := Quotient (MulAction.orbitRel G E)
  let q : E → F := Quotient.mk _
  have heq : ∀ x y, q x = q y ↔ ∃ g : G, ((g, 1) : G × H) • y = x := fun _ _ => Quotient.eq
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let r : F → B := Quotient.lift p (by
    intro x y h
    obtain ⟨g, hg⟩ := (heq _ _).mp (Quotient.sound h)
    exact (hp.rel x y).mpr ⟨_, hg⟩)
  let act (h : H) : F → F := Quotient.lift (fun x => q (((1,h) : G × H) • x)) (by
    intro x y hxy

    obtain ⟨g, rfl⟩ := (heq _ _).mp (Quotient.sound hxy)
    apply (heq _ _).mpr
    exact ⟨g, by simp [← mul_smul, Prod.mk_mul_mk]⟩)
  let : MulAction H F :=
    { smul := act
      one_smul := by
        intro u
        obtain ⟨x, rfl⟩ := hq.surjective u
        change q (((1) : G × H) • x) = _
        rw [one_smul]
      mul_smul := by
        intro a b u
        obtain ⟨x, rfl⟩ := hq.surjective u
        change q (((1, a*b) : G × H) • x) = q (((1, a) : G × H) • ((1, b) : G × H) • x)
        simp [← mul_smul, Prod.mk_mul_mk] }
  refine ⟨inferInstance, F, inferInstance, inferInstance, q, r, inferInstance, ?_,
    ⟨hq.isQuotientMap, heq, ?_⟩, ⟨?_, ?_, ?_⟩, rfl⟩
  · constructor
    apply (IsOpenQuotientMap.prodMap (f := id) IsOpenQuotientMap.id hq).isQuotientMap.continuous_iff.mpr
    change Continuous fun x : H × E => q (((1, x.1) : G × H) • x.2)
    exact hq.continuous.comp (by fun_prop)
  · intro x
    exact (hp.finite x).preimage (f := fun g => (g, 1)) (fun _ _ _ _ h => congrArg Prod.fst h)

  · have hr : Continuous r := hq.isQuotientMap.continuous_iff.mpr hp.quotient.continuous
    exact IsQuotientMap.of_comp hq.continuous hr hp.quotient
  · intro u v
    obtain ⟨x, rfl⟩ := hq.surjective u
    obtain ⟨y, rfl⟩ := hq.surjective v
    constructor
    · intro he
      obtain ⟨⟨g,h⟩, rfl⟩ := (hp.rel x y).mp he
      refine ⟨h, Eq.symm ((heq _ _).mpr ⟨g, ?_⟩)⟩
      simp [← mul_smul, Prod.mk_mul_mk]
    · rintro ⟨h, he⟩
      rw [← he]
      exact (hp.rel (((1,h) : G × H) • y) y).mpr ⟨_, rfl⟩
  · intro u
    obtain ⟨x, rfl⟩ := hq.surjective u
    apply ((hp.finite x).image Prod.snd).subset
    intro h hh
    obtain ⟨g, hg⟩ := (heq x (((1,h) : G × H) • x)).mp (Eq.symm hh)
    refine ⟨(g,h), ?_, rfl⟩
    simpa [← mul_smul, Prod.mk_mul_mk] using hg

/-- Pull back the action via a surjective homomorphism with finite kernel. -/
theorem AlmostFreeQuotient.pull [MulAction G E] [ContinuousSMul G E] {p : E → B}
    (hp : AlmostFreeQuotient G p)
    (f : H →* G) (hc : Continuous f) (hs : Surjective f)
    (hf : ({g | f g = 1} : Set H).Finite) :
    ∃ _ : MulAction H E, ContinuousSMul H E ∧ AlmostFreeQuotient H p := by
  let : MulAction H E := MulAction.compHom E f
  refine ⟨inferInstance, ⟨?_⟩, hp.quotient, ?_, ?_⟩
  · change Continuous (fun x : H × E => f x.1 • x.2)
    fun_prop
  · intro x y
    rw [hp.rel]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨h, rfl⟩ := hs g
      exact ⟨h, hg⟩
    · rintro ⟨h, hh⟩
      exact ⟨f h, hh⟩
  · intro x
    refine (hp.finite x).preimage' (f := f) (fun g _ => ?_)
    obtain ⟨h, rfl⟩ := hs g
    apply (hf.image (· * h)).subset
    intro t ht
    refine ⟨t * h⁻¹, ?_, inv_mul_cancel_right t h⟩
    have : f t = f h := ht
    change f (t * h⁻¹) = 1
    simp [this]

end Yamabe.Continuation.RationalCohomology.Orbit

end

end OAI
