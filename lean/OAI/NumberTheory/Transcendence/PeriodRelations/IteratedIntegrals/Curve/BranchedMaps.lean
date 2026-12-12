module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import Mathlib.Topology.IsLocalHomeomorph
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Analytic.Manifold
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Branched maps of curves

For Paper 5. Basic surface facts on Y.C, branched map facts,
algebraic points, and a few topology inputs.

`Branching`, `Points`, `Disk`: theorem nodes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Analytic Topology Filter

variable (Y : Curve)

lemma pureDim : PureDim Y.C 1 := fun x => Y.good.dim _ ▸ Y.X.π.hasDim_an x

instance : CManifold Y.C := Y.pureDim.cManifold

instance : CompactSpace Y.C := by
  let : IsProper Y.X.π := IsProjective.isProper _
  exact Y.X.π.compactSpace_an MixedTate.qfiber

instance : T2Space Y.C := by
  exact Y.X.π.t2Space_an MixedTate.qfiber

instance : SecondCountableTopology Y.C := by
  let := Y.pureDim.charted
  exact ChartedSpace.secondCountable_of_sigmaCompact (Cn 1) Y.C

instance : LocallyPathConnectedSpace Y.C := by
  let := Y.pureDim.charted
  exact ChartedSpace.locallyPathConnectedSpace (Cn 1) Y.C

lemma exists_chart (x : Y.C) : ∃ e : Chart Y.C ℂ, x ∈ e.source ∧ e x = 0 := by
  obtain ⟨e,he⟩ := Y.pureDim x
  let f := e.trans (Chart.ofCLE (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ))
  have hf : x ∈ f.source := by simp [f,he]
  let j : Chart ℂ ℂ :=
    RegChart.ofHomeomorph (Homeomorph.subRight (f x))
      (fun _ => regAt_id.sub regAt_const)
      (fun _ => regAt_id.add regAt_const)
  exact ⟨f.trans j, ⟨hf, Set.mem_univ _⟩, sub_self _⟩

lemma chart_tendsto_punctured {X Z : Type*}
    [TopologicalSpace X] [Plots X] [TopologicalSpace Z] [Plots Z]
    (e : Chart X Z) {x : X} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx),
    self_mem_nhdsWithin] with z hz hne
  exact fun h => hne (e.toOpenPartialHomeomorph.injOn hz hx h)

instance (x : Y.C) : (𝓝[≠] x).NeBot := by
  obtain ⟨e,he,_⟩ := Y.exists_chart x
  simpa [he] using (chart_tendsto_punctured e.symm (e.map_source he)).neBot

instance : Infinite Y.C :=
  Set.infinite_univ_iff.mp (infinite_of_mem_nhds (Classical.ofNonempty : Y.C) univ_mem)

variable {X Y Z : Curve}

/-- Topological local multiplicity, by counting nearby preimages. -/
def HasMult (f : X.C → Y.C) (x : X.C) (m : ℕ) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ U ∈ 𝓝 x, U ⊆ W →
    ∀ᶠ y in 𝓝[≠] f x, (U ∩ f ⁻¹' {y}).Finite ∧ (U ∩ f ⁻¹' {y}).ncard = m

def mult (f : X.C → Y.C) (x : X.C) : ℕ :=
  Classical.epsilon (HasMult f x)

lemma HasMult.unique {f : X.C → Y.C} {x : X.C} {m n : ℕ}
    (hm : HasMult f x m) (hn : HasMult f x n) : m = n := by
  obtain ⟨U,hU,h⟩ := hm
  obtain ⟨V,hV,k⟩ := hn
  obtain ⟨_,⟨_,a⟩,_,b⟩ :=
    ((h _ (inter_mem hU hV) Set.inter_subset_left).and
      (k _ (inter_mem hU hV) Set.inter_subset_right)).exists
  exact a.symm.trans b

lemma HasMult.mult_eq {f : X.C → Y.C} {x : X.C} {m : ℕ}
    (hm : HasMult f x m) : mult f x = m :=
  (Classical.epsilon_spec (p := HasMult f x) ⟨m,hm⟩).unique hm

/-- Generic fiber cardinality. -/
def degree (f : X.C → Y.C) : ℕ :=
  Classical.epsilon fun d => ∀ᶠ y in cofinite, (f ⁻¹' {y}).ncard = d

/-- The basic facts of a branched cover. -/
structure Branched (f : X.C → Y.C) : Prop where
  hol (x : X.C) : HolAt f x
  surjective : Function.Surjective f
  isOpenMap : IsOpenMap f
  degree_pos : 0 < degree f
  mult_pos (x : X.C) : 0 < mult f x
  hasMult (x : X.C) : HasMult f x (mult f x)
  normal_form (x : X.C) (d : Chart Y.C ℂ) :
    f x ∈ d.source → d (f x) = 0 →
    ∃ e : Chart X.C ℂ, x ∈ e.source ∧ e x = 0 ∧
      ∀ᶠ z in 𝓝 x, d (f z) = e z ^ mult f x
  finite_fiber (y : Y.C) : (f ⁻¹' {y}).Finite
  finite_branch : Set.Finite {x | mult f x ≠ 1}
  sum_mult (y : Y.C) :
    ∑ x ∈ (finite_fiber y).toFinset, mult f x = degree f
  generic : ∀ᶠ y in cofinite, (f ⁻¹' {y}).ncard = degree f
  ncard_eq_degree (y : Y.C) :
    (f ⁻¹' {y}).ncard = degree f ↔ ∀ x, f x = y → mult f x = 1
  mult_one (x : X.C) :
    mult f x = 1 ↔ IsLocalHomeomorphOn f {x}
  chart_of_mult_one (x : X.C) :
    mult f x = 1 → ∃ e : Chart X.C Y.C, x ∈ e.source ∧ ⇑e = f
  degree_one : degree f = 1 ↔ Function.Injective f

/-- Not factoring through Spec. -/
def Nonconstant (f : X.X ⟶ Y.X) : Prop :=
  ¬∃ p, f = X.X.toBase ≫ p

class Branching : Prop where
  branched {X Y : Curve} {f : X.C → Y.C} :
    (∀ x, HolAt f x) → (∃ x x', f x ≠ f x') → Branched f
  finite_equalizer {X Y : Curve} {f g : X.C → Y.C} :
    (∀ x, HolAt f x) → (∀ x, HolAt g x) → f ≠ g → Set.Finite {x | f x = g x}
  pathConnected_compl {X : Curve} {s : Set X.C} :
    s.Finite → IsPathConnected sᶜ

export Branching (branched finite_equalizer pathConnected_compl)

class Points : Prop extends Branching where
  denseRange_atC (Y : Curve) : DenseRange Y.atC
  infinite_p (Y : Curve) : Infinite Y.P
  hom_ext {X Y : Curve} {f g : X.X ⟶ Y.X} : (∀ x : X.P, f.pt x = g.pt x) → f = g
  algebraic_of_equal {X Y : Curve} {f g : X.X ⟶ Y.X} :
    f ≠ g → ∀ x : X.C, f.pt x = g.pt x → x ∈ Set.range X.atC

export Points (denseRange_atC infinite_p hom_ext algebraic_of_equal)
attribute [instance] Points.infinite_p

lemma holAt_pt (f : X.X ⟶ Y.X) (x : X.C) : HolAt f.pt x :=
  f.hom.regAt_an f.over _

lemma pt_atC (f : X.X ⟶ Y.X) (x : X.P) : f.pt (X.atC x) = Y.atC (f.pt x) :=
  SFT.pt_ratMap ..

variable (X) in
def constPt (y : Y.P) : X.X ⟶ Y.X :=
  X.X.toBase ≫ Y.X.ratEquiv y

@[simp]
lemma constPt_pt (x : X.P) (y : Y.P) : (X.constPt y).pt x = y := by
  rw [constPt, SFT.pt_comp, SFT.ratEquiv_pt, SFT.ratMap_id]

@[simp]
lemma constPt_pt_complex (x : X.C) (y : Y.P) :
    (X.constPt y).pt x = Y.atC y := by
  rw [constPt, SFT.pt_comp, SFT.ratEquiv_pt]

section
variable [Points]

lemma hom_ext_complex {f g : X.X ⟶ Y.X}
    (h : ∀ x : X.C, f.pt x = g.pt x) : f = g := by
  refine hom_ext fun x => Y.atC_injective ?_
  rw [← pt_atC, ← pt_atC, h]

lemma nonconstant_iff (f : X.X ⟶ Y.X) :
    Nonconstant f ↔ ∃ x x' : X.P, f.pt x ≠ f.pt x' := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨x⟩ := (inferInstance : Nonempty X.P)
    have e : f = X.constPt (f.pt x) := hom_ext (fun y => by rw [constPt_pt]; exact hh _ _)
    exact h ⟨_,e⟩
  · rintro ⟨x,x',h⟩ ⟨p,rfl⟩
    rw [SFT.pt_comp, SFT.pt_comp] at h
    exact h (congrArg p.pt (Subsingleton.elim ..))

lemma nonconstant_iff_complex (f : X.X ⟶ Y.X) :
    Nonconstant f ↔ ∃ x x' : X.C, f.pt x ≠ f.pt x' := by
  constructor
  · intro h
    obtain ⟨x,x',hne⟩ := (nonconstant_iff f).mp h
    refine ⟨X.atC x, X.atC x', ?_⟩
    rw [pt_atC, pt_atC]
    exact Y.atC_injective.ne hne
  · rintro ⟨x,x',h⟩ ⟨p,rfl⟩
    rw [SFT.pt_comp, SFT.pt_comp] at h
    exact h (congrArg p.pt (Subsingleton.elim ..))

variable {f : X.X ⟶ Y.X}

lemma Nonconstant.branched (h : Nonconstant f) : Branched f.pt :=
  Branching.branched (holAt_pt f) ((nonconstant_iff_complex f).mp h)

lemma Nonconstant.algebraic (h : Nonconstant f)
    {x : X.C} {y : Y.P} (hx : f.pt x = Y.atC y) :
    x ∈ Set.range X.atC :=
  algebraic_of_equal (f := f) (g := X.constPt y) (fun e => h ⟨_,e⟩) x
    (by rw [hx,constPt_pt_complex])

lemma Nonconstant.surjective (h : Nonconstant f) :
    Function.Surjective (f.pt : X.P → Y.P) := by
  intro y
  obtain ⟨x,hx⟩ := h.branched.surjective (Y.atC y)
  obtain ⟨x,rfl⟩ := h.algebraic hx
  exact ⟨x,Y.atC_injective ((pt_atC ..).symm.trans hx)⟩

lemma Nonconstant.finite_fiber (h : Nonconstant f) (y : Y.P) :
    (f.pt ⁻¹' {y}).Finite := by
  refine ((h.branched.finite_fiber (Y.atC y)).preimage
    X.atC_injective.injOn).subset ?_
  intro x hx
  change f.pt x = y at hx
  change f.pt (X.atC x) = Y.atC y
  rw [pt_atC, hx]

lemma nonconstant_of_iso (f : X.X ≅ Y.X) :
    Nonconstant f.hom := by
  obtain ⟨x,x',h⟩ := exists_pair_ne X.P
  refine (nonconstant_iff _).mpr ⟨x,x',fun e => h ?_⟩
  simpa only [← SFT.pt_comp, f.hom_inv_id, SFT.pt_id] using congrArg f.inv.pt e

end

class Disk : Prop where
  disk (Y : Curve) (x : Y.C) :
    ∃ d : C(ℂ,Y.C), d 0 = x ∧ IsOpenEmbedding d
  rotation (Y : Curve) (f : Y.X ≅ Y.X) (x : Y.C) :
    f ≠ .refl _ → (∃ n : ℕ, 0 < n ∧ f.hom.pt^[n] = (id : Y.C → Y.C)) → f.hom.pt x = x →
    ∃ d : C(ℂ,Y.C), d 0 = x ∧ IsOpenEmbedding d ∧
      ∃ ζ : ℂ, ζ ≠ 1 ∧ ∀ z, f.hom.pt (d z) = d (ζ*z)
  cofinite_affine (Y : Curve) :
    ∃ (U : SchFT qbar) (j : U ⟶ Y.X), IsAffine U.X ∧ MixedTate.IsCurve U ∧
      IsOpenImmersion j.hom ∧ (Set.range (j.an MixedTate.qfiber))ᶜ.Finite ∧
      (Set.range (j.an MixedTate.qfiber))ᶜ.Nonempty

export Disk (disk rotation cofinite_affine)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
