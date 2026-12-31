module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico

/-!
# Offset orientation

We'll read a pairing through the masks parametrized by offsets **from Y
to X**, whereas we want to use the MS convention of integrating
over offsets from X to Y.

Here we prepare to use the inverse mask. In Locale, the Haar measure used
for offsets is unimodular. For inversion invariance use Haar uniqueness,
normalizing on an inversion-invariant compact neighborhood of the identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open _root_.MeasureTheory Measure _root_.Topology Set
open scoped Pointwise

private theorem inversion {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  obtain ⟨s, hs, h⟩ := exists_compact_mem_nhds (1 : G)
  have hm := Filter.inter_mem h (inv_mem_nhds_one G h)
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨s ∩ s⁻¹, hs.inter hs.inv⟩, 1, mem_interior_iff_mem_nhds.mpr hm⟩
  have invK : (K : Set G)⁻¹ = K := by
    change s⁻¹ ∩ s⁻¹⁻¹ = s ∩ s⁻¹
    rw [inv_inv, inter_comm]
  have a := haarMeasure_unique μ.inv K
  rw [inv_apply, invK] at a
  exact ⟨a.trans (haarMeasure_unique μ K).symm⟩

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  {q : Nat.Primes} {l : S.Scope q}
local notation "Region" => Set (Offset S.n k)

/-- One can also ask for a reading on a patch with a null boundary,
without specifying whether it's literally Borel. Use its closure
as Borel representative in the construction. -/
def outerMask {E : Set (Offset S.n k)}
    (hc : IsCompact (closure E)) (hn : Offset.Haar S.n k S.b (frontier E) = 0) :
    Anchor.Plaque S :=
  ⟨closure E, {
    measurableSet := isClosed_closure.measurableSet
    null := measure_mono_null frontier_closure_subset hn
    compact := by simpa only [closure_closure] using hc
  }⟩

theorem outerMask_ae {E : Set (Offset S.n k)}
    (hc : IsCompact (closure E)) (hn : Offset.Haar S.n k S.b (frontier E) = 0) :
    E =ᵐ[Offset.Haar S.n k S.b] (outerMask hc hn : Set (Offset S.n k)) := by
  have h : ∀ᵐ x ∂(Offset.Haar S.n k S.b), x ∉ frontier E := ae_iff.mpr (by simpa using hn)
  refine h.mono fun x hx => propext ⟨fun a => subset_closure a, ?_⟩
  change x ∈ closure E → x ∈ E
  intro h
  exact interior_subset <| by_contradiction fun hn => hx ⟨h, hn⟩

variable [HaveLocale] (l)

include l

theorem invInvariant : (Offset.Haar S.n k S.b).IsInvInvariant := by
  let := l.action
  let : (Offset.Haar S.n k S.b).IsMulRightInvariant :=
    (HaveLocale.ok l).isMulRightInvariant
  exact inversion _

def reverse (l : S.Scope q) (Ω : Anchor.Plaque S) : Anchor.Plaque S :=
  ⟨(Ω : Region)⁻¹, by
    let := invInvariant l
    refine {
      measurableSet := Ω.measurableSet.inv
      null := ?_
      compact := ?_ }
    · have he : frontier ((Ω : Region)⁻¹) = (frontier (Ω : Region))⁻¹ :=
        ((Homeomorph.inv _).preimage_frontier _).symm
      rw [he, measure_inv]
      exact Ω.property.null
    · rw [← inv_closure]
      exact Ω.property.compact.inv⟩

theorem closure_reverse (Ω : Anchor.Plaque S) :
    closure (reverse l Ω : Region) = (closure (Ω : Region))⁻¹ :=
  (inv_closure _).symm

theorem integral_reverse (Ω : Anchor.Plaque S) (L : Offset S.n k → ℂ) :
    ∫ g in (reverse l Ω : Region), L g⁻¹ ∂(Offset.Haar S.n k S.b) =
    ∫ g in (Ω : Region), L g ∂(Offset.Haar S.n k S.b) := by
  let := invInvariant l
  exact (measurePreserving_inv _).setIntegral_preimage_emb
    (Homeomorph.inv _).measurableEmbedding L _

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
