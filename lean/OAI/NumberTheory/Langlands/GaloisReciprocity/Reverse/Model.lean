module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Packet
public import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Descent to finite coefficients

Descend a packet as soon as the summands and weights are defined over the smaller field.
If K/L algebraic and our function lands in L, being constituents in the translation
representation lets us do this over a finite extension of L.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {L K G I : Type} [Field L] [Field K] [Algebra L K] [Group G]

/-! ### Descent of all the properties -/

section
variable [IsAlgClosed K]

open scoped TensorProduct in
private theorem central {X : FRep L G} (s : (X.baseChange K).Simple)
    (p : End L X) (t : X.Hom X) (x : X) : t (p x) = p (t x) := by
  have h := s.centralizes (LinearMap.baseChange K p) (t.baseChange K) ((1 : K) ⊗ₜ[L] x)
  rw [LinearMap.baseChange_tmul, Hom.baseChange_tmul,
    Hom.baseChange_tmul, LinearMap.baseChange_tmul] at h
  exact X.injective_toBaseChange K h

variable [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace G]
  [IsTopologicalRing K] [IsTopologicalRing L]
  [Fintype I] {V : I → FRep K G} {u : I → K}
  {W : I → FRep L G} {w : I → L}

theorem Packet.descend {r : ℕ} {f : G → L}
    (p : Packet (algebraMap L K ∘ f) r V u)
    (ti : Topology.IsInducing (algebraMap L K))
    (e : ∀ i, ((W i).baseChange K).Iso (V i))
    (m : ∀ i, algebraMap L K (w i) = u i) :
    Packet f r W w := by
  have s (i) := (e i).simple.mpr (p.simple i)
  have sw (i) := (s i).of_baseChange
  have dw : Pairwise fun i j => ¬(W i).Iso (W j) := by
    intro i j ne h
    exact p.distinct ne ((e i).symm.trans ((h.baseChange K).trans (e j)))
  have nz (i) : w i ≠ 0 := fun h => p.nz i (by rw [← m, h, map_zero])
  refine ⟨fun i => ?_, sw, dw, nz, ?_, ?_, ?_, nondegenerate nz⟩
  · exact (isContinuous_baseChange_iff ti).mp ((e i).isContinuous_iff.mpr (p.cont i))
  · intro g
    apply (algebraMap L K).injective
    rw [map_sum]
    exact (p.expansion g).trans (Finset.sum_congr rfl fun i _ => by
      rw [← (e i).char, char_baseChange, map_mul, m])
  · exact p.dimension.trans (Finset.sum_congr rfl fun i _ => by
      rw [← (e i).dim, dim_baseChange])
  · intro x
    obtain ⟨a, h⟩ := density_simple W sw dw x (fun i => central (s i) _)
    exact ⟨a, funext h⟩

end

/-! ### Find fields of definition -/

open Filter IntermediateField

variable (L) in
private theorem one_value (x : K) :
    ∀ᶠ s : Finset K in atTop, x ∈ adjoin L (s : Set K) := by
  classical
  filter_upwards [eventually_ge_atTop ({x} : Finset K)] with s hs
  exact subset_adjoin _ _ (Finset.singleton_subset_iff.mp hs)

private theorem span_value {f : G → L} (x : translateSpan (algebraMap L K ∘ f)) :
    ∀ᶠ s : Finset K in atTop, ∀ g, x.val g ∈ adjoin L (s : Set K) := by
  obtain ⟨x, hx⟩ := x
  change ∀ᶠ s : Finset K in atTop, ∀ g, x g ∈ adjoin L (s : Set K)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl⟩ := hx
    exact .of_forall fun s _ => (adjoin L _).algebraMap_mem _
  | zero => exact .of_forall fun s _ => (adjoin L _).zero_mem
  | add _ _ _ _ h i =>
    filter_upwards [h, i] with s a b
    exact fun g => (adjoin L _).add_mem (a g) (b g)
  | smul c _ _ h =>
    filter_upwards [one_value L c, h] with s a b
    exact fun g => (adjoin L _).mul_mem a (b g)

variable {f : G → L} (h : FiniteTranslates (algebraMap L K ∘ f))

private theorem coeff_value (x : translateRep h) (l : Dual K (translateRep h)) :
    ∀ᶠ s : Finset K in atTop, ∀ g, l ((translateRep h).ρ g x) ∈ adjoin L (s : Set K) := by
  have hl : l ∈ Submodule.span K (Set.range h.ev) := h.span_ev.symm ▸ Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨t, rfl⟩ := hl
    exact (span_value x).mono fun _ a g => a (t * g)
  | zero => exact .of_forall fun s _ => (adjoin L _).zero_mem
  | add _ _ _ _ h i =>
    filter_upwards [h, i] with s a b
    exact fun g => (adjoin L _).add_mem (a g) (b g)
  | smul c _ _ h =>
    filter_upwards [one_value L c, h] with s a b
    exact fun g => (adjoin L _).mul_mem a (b g)

private theorem model {X : FRep K G} (em : X.Embeds (translateRep h)) :
    ∀ᶠ s : Finset K in atTop, ∃ Y : FRep (adjoin L (s : Set K)) G, (Y.baseChange K).Iso X := by
  obtain ⟨i, hi⟩ := em
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let b := finBasis K X
  have m : ∀ᶠ s : Finset K in atTop, ∀ j k g, X.toMatrix b g j k ∈ adjoin L (s : Set K) := by
    refine eventually_all.mpr (fun j => eventually_all.mpr fun k => ?_)
    filter_upwards [coeff_value h (i (b k)) (b.coord j ∘ₗ p)] with s hs
    intro g
    specialize hs g
    rw [← i.comm, LinearMap.comp_apply,
      show p (i _) = _ from DFunLike.congr_fun hp (X.ρ g (b k))] at hs
    rw [toMatrix_apply, LinearMap.toMatrix_apply]
    exact hs
  filter_upwards [m] with s hs
  exact X.exists_map_iso_of_toMatrix b (algebraMap (adjoin L (s : Set K)) K)
    (fun g j k => ⟨⟨_, hs j k g⟩, rfl⟩)

variable [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace G] [Fintype I]

/-- Models of the packet data over a finite subextension, satisfying the conclusions
already over the smaller field. -/
def HasFiniteModel (f : G → L) (r : ℕ) (V : I → FRep K G) (u : I → K) : Prop :=
  ∃ E : IntermediateField L K, FiniteDimensional L E ∧
    ∃ (W : I → FRep E G) (w : I → E),
      (∀ i, ((W i).baseChange K).Iso (V i)) ∧
      (∀ i, algebraMap E K (w i) = u i) ∧
      Packet (algebraMap L E ∘ f) r W w

theorem Packet.model_exists [IsAlgClosed K] [Algebra.IsAlgebraic L K]
    {V : I → FRep K G} {u : I → K} {r : ℕ}
    (p : Packet (algebraMap L K ∘ f) r V u)
    (em : ∀ i, (V i).Embeds (translateRep h)) :
    HasFiniteModel f r V u := by
  classical
  obtain ⟨s, m, b⟩ := ((eventually_all.mpr (fun i => model h (em i))).and
    (eventually_all.mpr (fun i => one_value L (u i)))).exists
  choose W e using m
  let E := adjoin L (s : Set K)
  refine ⟨E, finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _),
    W, fun i => ⟨_, b i⟩, e, fun _ => rfl, ?_⟩
  have : IsTopologicalRing E := inferInstanceAs (IsTopologicalRing E.toSubalgebra.toSubring)
  exact Packet.descend (u := u) p ⟨rfl⟩ e (fun _ => rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
