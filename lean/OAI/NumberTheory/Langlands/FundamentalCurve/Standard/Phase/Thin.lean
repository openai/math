module

public import OAI.MeasureTheory.Langlands.BoundaryBasic
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Thin cylindrical events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory LieQuotient TopologicalSpace Set

variable {G : Type} [Group G] [TopologicalSpace G]

class Meshes : Prop where
  supplies (K : Type) [Group K] [TopologicalSpace K] [IsCompactLie K]
      [MeasurableSpace K] [BorelSpace K] : Nonempty (ThinMesh K)

/-- Thin boundary event through one Lie quotient. -/
def Through (q : LieQuotient G) (e : Set G) :=
  ∃ U : Set q.G, HasThinBoundary U ∧ e = q.proj ⁻¹' U

def Thin (e : Set G) := ∃ q, Through q e

namespace Through

variable (q : LieQuotient G)

lemma of {U : Set q.G} (h : HasThinBoundary U) : Through q (q.proj ⁻¹' U) :=
  ⟨_,h,rfl⟩

lemma empty : Through q ∅ := ⟨∅,.empty,rfl⟩
lemma univ : Through q univ := ⟨Set.univ,.univ,rfl⟩

variable {q} {e d : Set G}

lemma thin (h : Through q e) : Thin e := ⟨q,h⟩

lemma measurableSet [MeasurableSpace G] [BorelSpace G]
    (h : Through q e) : MeasurableSet e := by
  obtain ⟨_,h,rfl⟩ := h
  exact h.measurableSet.preimage q.proj.continuous.measurable

lemma inter (h : Through q e) (g : Through q d) : Through q (e ∩ d) := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,g,rfl⟩ := g
  exact ⟨_,h.inter g,rfl⟩
lemma compl (h : Through q e) : Through q eᶜ := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_,h.compl,rfl⟩

lemma slide (h : Through q e) (x : G) : Through q ((· * x) ⁻¹' e) := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_,h.mul_right (q.proj x), by ext; simp⟩

lemma mono {p : LieQuotient G} (h : Through q e) (le : q ≤ p) : Through p e := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, h.preimage (projOfLE le) (projOfLE_surjective le), by ext; simp⟩

end Through

namespace Thin

variable {e d : Set G}

lemma measurableSet [MeasurableSpace G] [BorelSpace G] (h : Thin e) :
    MeasurableSet e := let ⟨_,h⟩ := h; h.measurableSet
lemma compl (h : Thin e) : Thin eᶜ := let ⟨_,h⟩ := h; h.compl.thin
lemma slide (h : Thin e) (x : G) : Thin ((· * x) ⁻¹' e) :=
  let ⟨_,h⟩ := h; (h.slide x).thin


lemma empty : Thin (∅ : Set G) := (Through.empty ⊥).thin

lemma univ : Thin (univ : Set G) := (Through.univ ⊥).thin

variable [CompactSpace G] [IsTopologicalGroup G]

lemma inter (h : Thin e) (g : Thin d) : Thin (e ∩ d) :=
  let ⟨_,h⟩ := h
  let ⟨_,g⟩ := g
  ((h.mono le_sup_left).inter (g.mono le_sup_right)).thin
lemma union (h : Thin e) (g : Thin d) : Thin (e ∪ d) := by
  simpa [Set.compl_inter] using (h.compl.inter g.compl).compl

variable [Meshes] [T2Space G]

lemma basis {x : G} {V} (h : V ∈ nhds x) : ∃ e, Thin e ∧ IsOpen e ∧ x ∈ e ∧ e ⊆ V := by
  obtain ⟨q,U,o,m,s⟩ := LieQuotient.basis h
  obtain ⟨M⟩ := Meshes.supplies q.G
  obtain ⟨W,incl,sub,op,th⟩ := M.exists_open_thin isCompact_singleton o (singleton_subset_iff.mpr m)
  exact ⟨_, (Through.of q th).thin,op.preimage q.proj.continuous,incl rfl,
    (preimage_mono sub).trans s⟩

lemma generates [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] :
    MeasurableSpace.generateFrom {e : Set G | Thin e} = ‹_› := by
  apply le_antisymm (MeasurableSpace.generateFrom_le (fun _ h => measurableSet h))
  have : IsTopologicalBasis {e : Set G | IsOpen e ∧ Thin e} := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1) fun x U hx o => ?_
    obtain ⟨_,t,u,m,s⟩ := basis (o.mem_nhds hx)
    exact ⟨_,⟨u,t⟩,m,s⟩
  rw [BorelSpace.measurable_eq (α := G),this.borel_eq_generateFrom]
  exact MeasurableSpace.generateFrom_mono (fun _ h => h.2)

end Thin
lemma throughHas [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {e : Set G}
    (h : Thin e) : HasThinBoundary e := by
  obtain ⟨q,_,t,rfl⟩ := h
  exact t.preimage _ q.proj_surjective

lemma thin_generates [Meshes] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] :
    MeasurableSpace.generateFrom {e : Set G | HasThinBoundary e} = ‹_› :=
  le_antisymm (MeasurableSpace.generateFrom_le (fun _ h => HasThinBoundary.measurableSet h))
    ((Thin.generates (G := G)).ge.trans
      (MeasurableSpace.generateFrom_mono (fun _ h => throughHas h)))

variable {H : Type} [Group H] [TopologicalSpace H]
    [CompactSpace G] [IsTopologicalGroup G]

lemma Through.preimage {q} {e} (h : Through q e)
    (p : G →ₜ* H) (hp : Function.Surjective p) :
    Through (ofHom (q.proj.comp p)) (p ⁻¹' e) := by
  let f := q.proj.comp p
  have surj : Function.Surjective (ofHomIncl f) := by
    intro x
    obtain ⟨g,rfl⟩ := (q.proj_surjective.comp hp : Function.Surjective f) x
    exact ⟨_,ofHomIncl_proj f g⟩
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, h.preimage _ surj, by ext; simp [f]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
