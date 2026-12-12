module

public import OAI.Analysis.AnalyticRetraction
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SmoothLoci

import Mathlib.Analysis.Analytic.Polynomial

/-!
# Paths in smooth opens of algebraic loci

A smooth open can be read in affine charts with the induced complex
topology. Restriction to a chart containing the chosen point induces a
surjection on fundamental groups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter _root_.Topology OAI.Analysis

variable {X : Type} [TopologicalSpace X] {A : Set X}

open MvPolynomial

structure AffineLocusChart (F : CF) (op : Set X → Prop) where
  I : Type
  [finite : Fintype I]
  dom : Set (I → ℂ)
  eval : dom → X
  closed : ∃ S : Set (MvPolynomial I F), dom = {y | ∀ p ∈ S, aeval y p = 0}
  emb : IsOpenEmbedding eval
  send (p : MvPolynomial I F) :
    op (eval '' {y | aeval y.val p ≠ 0})
  pull {A : Set X} : op A → ∀ y ∈ eval ⁻¹' A,
    ∃ p : MvPolynomial I F, aeval y.val p ≠ 0 ∧
      {w | aeval w.val p ≠ 0} ⊆ eval ⁻¹' A

attribute [instance] AffineLocusChart.finite

omit [TopologicalSpace X] in
/-- Closure of a point using the given opens. -/
def locusOfOpens (op : Set X → Prop) (x : X) : Set X :=
  {y | ∀ A, op A → y ∈ A → x ∈ A}

variable {F : CF} {op : Set X → Prop}

namespace AffineLocusChart

variable (D : AffineLocusChart F op) (U : Set X)

/-- Pull back a subset to affine coordinates. -/
def pullback : Set (D.I → ℂ) :=
  {y | ∃ h : y ∈ D.dom, D.eval ⟨y, h⟩ ∈ U}

theorem pullback_locusOfOpens (x : D.dom) : D.pullback (locusOfOpens op (D.eval x)) = algLocus F x.val := by
  ext y
  constructor
  · rintro ⟨hy, h⟩ p hp
    by_contra ne
    obtain ⟨w, hn, e⟩ := h _ (D.send p) ⟨⟨y, hy⟩, ne, rfl⟩
    cases D.emb.injective e
    exact hn hp
  · intro h
    have hy : y ∈ D.dom := by
      obtain ⟨S, e⟩ := D.closed
      have hx := e.subset x.2
      rw [e]
      exact fun p hp => h p (hx p hp)
    refine ⟨hy, fun A ha hm => ?_⟩
    obtain ⟨p, hp, hs⟩ := D.pull ha ⟨y, hy⟩ hm
    exact hs (a := x) (fun e => hp (h p e))

theorem isOpen_range : op (range D.eval) := by
  simpa using D.send 1

theorem mem_range_of_mem_locusOfOpens {x : X} {y : D.dom} (h : D.eval y ∈ locusOfOpens op x) : x ∈ range D.eval :=
  h _ D.isOpen_range (mem_range_self _)

def chartPoint : D.pullback U → D.dom :=
  fun y => ⟨y.val, y.property.choose⟩

def project : D.pullback U → U :=
  fun y => ⟨D.eval (D.chartPoint U y), y.property.choose_spec⟩

theorem range_project :
    range (D.project U) = (Subtype.val ⁻¹' range D.eval) := by
  ext
  constructor
  · rintro ⟨w, rfl⟩; exact mem_range_self _
  · rintro ⟨w, hw⟩
    exact ⟨⟨w.val, w.property, hw.symm ▸ Subtype.property _⟩, Subtype.ext hw⟩

theorem isOpenEmbedding_project : IsOpenEmbedding (D.project U) := by
  constructor
  · have hr : IsEmbedding (D.chartPoint U) :=
      IsEmbedding.subtypeVal.of_comp_iff.mp (show IsEmbedding (Subtype.val ∘ D.chartPoint U) from
        IsEmbedding.subtypeVal)
    rw [← IsEmbedding.subtypeVal.of_comp_iff]
    exact D.emb.isEmbedding.comp hr
  · rw [range_project]
    exact D.emb.isOpen_range.preimage continuous_subtype_val

def inclusion : C(D.pullback U, U) := ⟨D.project U, (D.isOpenEmbedding_project U).continuous⟩

end AffineLocusChart

/-- A smooth open of a locus described in a chosen affine cover. -/
structure SmoothLocusOpen (cover : Set (AffineLocusChart F op)) (x : X) (U : Set X) : Prop where
  covers : ∀ y, ∃ D ∈ cover, y ∈ range D.eval
  mem : x ∈ U
  subset : U ⊆ locusOfOpens op x
  smooth : ∀ D ∈ cover, ∀ a : D.dom, D.eval a = x → AlgebraicLocus.SmoothOpen F a.val (D.pullback U)

/-- Smooth affine opens of a locus admit local analytic retractions. -/
def SmoothOpenHasAnalyticRetractions (F : CF) : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → ℂ} {V}, AlgebraicLocus.SmoothOpen F x V → HasLocalAnalyticRetractions V

variable {cover : Set (AffineLocusChart F op)} {x : X} {U : Set X}

theorem SmoothLocusOpen.analyticAvoidanceAt (hu : SmoothLocusOpen cover x U) (hr : SmoothOpenHasAnalyticRetractions F)
    (opA : op A) (y : U) :
    HasAnalyticAvoidanceAt ((Subtype.val : U → X) ⁻¹' A) y := by
  obtain ⟨D, d, hy⟩ := hu.covers y
  obtain ⟨z, rfl⟩ := (D.range_project U).symm.subset hy
  obtain ⟨a, ha⟩ := D.mem_range_of_mem_locusOfOpens (y := D.chartPoint U z) (hu.subset (D.project U z).property)
  apply HasAnalyticAvoidanceAt.of_openEmbedding (D.isOpenEmbedding_project U)
  refine (hr (hu.smooth D d a ha)).analyticAvoidanceAt ?_ z
  intro w hw
  obtain ⟨p, pn, ps⟩ := D.pull opA (D.chartPoint U w) hw
  refine ⟨fun v => aeval v p, ?_, pn, ?_⟩
  · intro v _
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  · intro u n
    by_contra nz
    exact n (ps (a := D.chartPoint U u) nz)

theorem SmoothLocusOpen.fundamentalGroup_map_surjective (hu : SmoothLocusOpen cover x U) (hr : SmoothOpenHasAnalyticRetractions F)
    (D : AffineLocusChart F op) (z : D.pullback U) :
    Function.Surjective (FundamentalGroup.map (D.inclusion U) z) := by
  refine fundamentalGroup_map_surjective_of_analyticAvoidance _ (D.isOpenEmbedding_project U) ?_ _
  intro y
  change HasAnalyticAvoidanceAt (range (D.project U)) y
  rw [D.range_project]
  exact hu.analyticAvoidanceAt hr D.isOpen_range y

/-- Thus any loop action has exactly the same image on restriction.
Apply in particular to the action on Betti coordinates; on the affine
chart one can then use the marking description. -/
theorem SmoothLocusOpen.range_comp_fundamentalGroup_map (hu : SmoothLocusOpen cover x U) (hr : SmoothOpenHasAnalyticRetractions F)
    (D : AffineLocusChart F op) (z : D.pullback U)
    {G : Type} (ρ : FundamentalGroup U (D.inclusion U z) → G) :
    range ρ = range (ρ ∘ FundamentalGroup.map (D.inclusion U) z) := by
  rw [range_comp, (hu.fundamentalGroup_map_surjective hr D z).range_eq, image_univ]

end OAI.NumberTheory.Transcendence.IteratedPeriods
