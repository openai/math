module

public import OAI.NumberTheory.Langlands.Plaques.Stone
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# A plaque-based patrol

Paper 4, pressure sampling (`force:tail`, `esc:deep`, etc).

This low-level API describes the output of sampling as used **per orbit
of labels**, with all trial lists fixed before choosing the orbit or
evaluating the potential. It describes the count bound separately from
the secant guarantee.

The guarantee lets us restrict, separately over each marked root
template, to **any transversal** modulo its compact open subgroup;
we need not pay for all translates of a trial under that subgroup.

We give a lemma for transferring hits to a specified collection of
archimedean patches at the finite index. This works with a nonsaturated
ultrafilter. We only need a finite subcollection covering on the
compact range in question.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology Set MulOpposite

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]

/-- The labels realizing a marked root template, and the subgroup
stabilizing the template. -/
structure PlaqueRoot (P : Plaques J D) where
  K : Subgroup J
  compactK : IsCompact (K : Set J)
  openK : IsOpen (K : Set J)
  S : Set D
  large : S ∈ P.large
  fixed : Plaques.Fixed K S

variable {P : Plaques J D}

namespace PlaqueRoot

variable (r : PlaqueRoot P)

/-- Occurrences seen from the synthetic label `a`. -/
def occ (a : P.Stone) : Set J :=
  (fun g => op g • a) ⁻¹' P.extend r.S

/-- `e` contains a representative of each occurrence mod `K`. -/
def Meets (a : P.Stone) (e : Set J) : Prop :=
  ∀ g ∈ r.occ a, ∃ k ∈ r.K, g * k ∈ e

lemma mem_occ_diagram (g : J) (x : D) :
    g ∈ r.occ (P.diagram x) ↔ op g • x ∈ r.S := by
  rw [occ, mem_preimage, ← P.diagram_smul, ← mem_preimage, P.diagram_preimage_extend r.large]

end PlaqueRoot

/-- A patrol of trials indexed by finitely many root templates.
Each template has its (finite) trial set. -/
structure Patrol (P : Plaques J D) (X : Type*) where
  Root : Type
  [finite : Fintype Root]
  plaque : Root → PlaqueRoot P
  trial : Root → Finset X

attribute [instance] Patrol.finite

namespace Patrol

variable {X : Type*} (L : Patrol P X)

/-- Total weighted count (multiply by the appropriate power of slope
to compare with the total degree). -/
def total (wt : PlaqueRoot P → ℝ) : ℝ :=
  ∑ r : L.Root, (L.trial r).card * wt (L.plaque r)

/-- Some trial has property `p`, even requiring the occurrence `g`
to belong to any chosen transversal. -/
def Hits (a : P.Stone) (p : J → X → Prop) : Prop :=
  ∀ e : L.Root → Set J, (∀ r, (L.plaque r).Meets a (e r)) →
    ∃ r, ∃ g ∈ e r, g ∈ (L.plaque r).occ a ∧ ∃ x ∈ L.trial r, p g x

/-- There is a trial with low value through the depth `d` and small
secant slope. The trial center is transported to the given head-label
test by `g •`. We use `X` also as the space of centers; otherwise use
`Hits` directly. -/
def Finds [SMul J X] (ball : X → ℝ → Set X) (ξ c d j : ℝ)
    (a : P.Stone) (u : X → ℝ) : Prop :=
  L.Hits a fun g x =>
    let h t := sInf (u '' ball (g • x) t)
    h d < (⨅ x, u x) + ξ ∧ h d - h c < j * (d - c)

end Patrol

variable [IsTopologicalGroup J]

namespace PlaqueRoot

variable (r : PlaqueRoot P)

lemma mul_mem_occ {a : P.Stone} {g k : J} (hg : g ∈ r.occ a) (hk : k ∈ r.K) :
    g * k ∈ r.occ a := by
  have h : MapsTo (op k • ·) (P.diagram '' r.S) (P.diagram '' r.S) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨op k • x, ?_, P.diagram_smul x _⟩
    rwa [← mem_preimage, r.fixed k hk]
  rw [occ, mem_preimage, op_mul, mul_smul]
  exact h.closure (by fun_prop) hg

variable {I : Type*} {U : Ultrafilter I} {a : P.Stone} {d : I → D}

lemma eventually_occ (lim : Tendsto (P.diagram ∘ d) ↑U (𝓝 a)) {g : J} (hg : g ∈ r.occ a) :
    ∀ᶠ i in (↑U : Filter I), op g • d i ∈ r.S := by
  simp only [← r.mem_occ_diagram, occ, mem_preimage] at *
  exact (tendsto_const_nhds.smul lim).eventually <|
    (P.clopen_extend r.large).isOpen.mem_nhds hg

/-- Transversal lemma for one template. The predicate for being "on"
a patch can include constraints such as a mask or a choice of
representative. It is indexed by the prospective transport `g`
to the moving head-label. -/
lemma meets_lift (lim : Tendsto (P.diagram ∘ d) ↑U (𝓝 a)) {B : Type*}
    (onPatch : B → I → J → Prop)
    (cover : ∀ g : J, ∃ F : Finset B,
      ∀ᶠ i in (↑U : Filter I), op g • d i ∈ r.S →
        ∃ b ∈ F, ∃ k ∈ r.K, onPatch b i (g * k)) :
    r.Meets a {g | ∃ b, ∃ γ : I → J, Tendsto γ ↑U (𝓝 g) ∧
      ∀ᶠ i in (↑U : Filter I), onPatch b i (γ i)} := by
  intro g hg
  obtain ⟨F,hF⟩ := cover g
  have h : ∀ᶠ i in (↑U : Filter I), ∃ b : F, ∃ k : r.K, onPatch b i (g * k) := by
    filter_upwards [hF, r.eventually_occ lim hg] with i h h'
    obtain ⟨b,hb,k,hk,t⟩ := h h'
    exact ⟨⟨b,hb⟩, ⟨k,hk⟩, t⟩
  obtain ⟨b,hb⟩ := frequently_exists.mp h.frequently
  let k (i : I) : r.K := Classical.epsilon (fun k : r.K => onPatch b i (g * k))
  let γ (i : I) : J := k i
  obtain ⟨k₀,hk₀,hlim⟩ := r.compactK.ultrafilter_le_nhds (U.map γ)
    (le_principal_iff.mpr (show ∀ᶠ i in (↑U : Filter I), γ i ∈ r.K from
       Eventually.of_forall fun i => (k i).property))
  change Tendsto γ ↑U (𝓝 k₀) at hlim
  exact ⟨k₀,hk₀,b,_,tendsto_const_nhds.mul hlim,
    (Ultrafilter.frequently_iff_eventually.mp hb).mono fun _ ex =>
      Classical.epsilon_spec ex⟩

end PlaqueRoot

namespace Patrol

variable {I X : Type*} {U : Ultrafilter I} {a : P.Stone} {d : I → D}
    {L : Patrol P X} {p : J → X → Prop}

/-- Realize a patrol hit with moving labels, on a **single**
patch, with the motions converging along the ultrafilter to the
required motion. -/
theorem Hits.lift (h : L.Hits a p) (lim : Tendsto (P.diagram ∘ d) ↑U (𝓝 a))
    {B : L.Root → Type*} (onPatch : ∀ r, B r → I → J → Prop)
    (cover : ∀ r (g : J), ∃ F : Finset (B r),
      ∀ᶠ i in (↑U : Filter I), op g • d i ∈ (L.plaque r).S →
        ∃ b ∈ F, ∃ k ∈ (L.plaque r).K, onPatch r b i (g * k)) :
    ∃ r g, g ∈ (L.plaque r).occ a ∧ ∃ x ∈ L.trial r, p g x ∧
      ∃ b, ∃ γ : I → J, Tendsto γ ↑U (𝓝 g) ∧
        ∀ᶠ i in (↑U : Filter I), onPatch r b i (γ i) := by
  obtain ⟨r,g,e,hg,x,hx,p⟩ := h _ fun r =>
    (L.plaque r).meets_lift lim (onPatch r) (cover r)
  exact ⟨r,g,hg,x,hx,p,e⟩

end Patrol
end OAI.NumberTheory.Langlands.LatticeModifications
