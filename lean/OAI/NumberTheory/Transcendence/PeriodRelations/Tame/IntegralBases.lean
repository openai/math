module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Integral bases: literal formulation

Additional backing for tame marking semantics, SEVEN paper 3:
compare with ℤ-bases of the torsion quotient, using integral
classes in the flatness criterion. Also locally extending from
the cell to neighborhoods in a larger good stratum.

See `Exact.literal`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics

open AlgebraicGeometry Module Submodule Set Filter Topology

namespace Literal

variable {A : Type} [CommRing A]
  (X : Cell (SchFT A)) (i : ℤ)

abbrev ZLat (s : Points A) :=
  X.HB s ℤ i ⧸ torsion ℤ (X.HB s ℤ i)

abbrev modTor (s : Points A) : X.HB s ℤ i →ₗ[ℤ] ZLat X i s :=
  (torsion ℤ _).mkQ

variable {X i}

/-- One class on the total over v, giving prescribed values on v ∩ u. -/
def Across (z : ∀ s, ZLat X i s) (u v : Set (Points A)) : Prop :=
  ∃ x, ∀ s : v, (s : Points A) ∈ u →
    modTor X i s (X.evB ℤ i (incl v) s rfl x) = z s

/-- Locally on u. Allows neighborhoods in u, also ambient neighborhoods. -/
def Relative (z : ∀ s, ZLat X i s) (u : Set (Points A)) : Prop :=
  ∀ s ∈ u, ∃ v ∈ 𝓝[u] s, Across z u v

/-- Locally extending even to the ambient. -/
def Ambient (z : ∀ s, ZLat X i s) (u : Set (Points A)) : Prop :=
  ∀ s ∈ u, ∃ v ∈ 𝓝 s, Across z u v

variable (X i)

/-- Literal basis and frame comparison results, using the
    identification e of lattice conventions. -/
structure Agreement (pieces : Filter (Set (Points A)))
    (e : ∀ s, ZLat X i s ≃ₗ[ℤ] X.lattice s i) : Prop where
  literal (s : Points A) (x) : (e s (modTor X i s x)).1 = X.castB s i ℤ ℚ x

  /-- BFrames cover piecewise relatively flat ℤ-bases. -/
  ofZ (n : Type) (z : ∀ s, Basis n ℤ (ZLat X i s))
    (flat : ∀ j, OnPieces (Relative (fun s => z s j))) :
    ∃ F : BFrame X i n, ∀ s j, (e s (z s j)).1 = F.b s j
  /-- BFrames are indeed piecewise flat ℤ-bases. Even global classes
      on each piece. Also ambient flatness if the whole stratum is good
      and strongly locally contractible. -/
  toZ (n : Type) (F : BFrame X i n) :
    ∃ z : ∀ s, Basis n ℤ (ZLat X i s),
      (∀ s j, (e s (z s j)).1 = F.b s j) ∧
      (∀ j, ∀ᶠ u in pieces, Across (fun s => z s j) u u) ∧
      (Good X univ → StronglyLocallyContractibleSpace (Points A) →
        ∀ j, ∀ᶠ u in pieces, Ambient (fun s => z s j) u)

end Literal
end OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
end
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
open AlgebraicGeometry Module Submodule Set Filter Topology
open Literal

variable {A : Type} [CommRing A]
  {X : Cell (SchFT A)} {i : ℤ}

private abbrev up (v : Set (Points A)) :=
  X.postS (SFT.anProbe (incl v)) i (algebraMap ℤ ℚ).toAddMonoidHom

private abbrev pull {w v : Set (Points A)} (h : w ⊆ v) :=
  X.resB ℚ i (incl w) (incl v)
    ⟨Set.inclusion h, continuous_inclusion _⟩ (fun _ => rfl)

private lemma ev_pull {w v : Set (Points A)} (h : w ⊆ v) (s : w)
    (x : X.probeB (incl v) ℚ i) :
    X.evB ℚ i (incl w) s rfl (pull h x) = X.evB ℚ i (incl v) (Set.inclusion h s) rfl x :=
  X.evB_resB ..

section
variable (e : ∀ s, ZLat X i s ≃ₗ[ℤ] X.lattice s i)
  (he : ∀ s x, (e s (modTor X i s x)).1 = X.castB s i ℤ ℚ x)
include he

private lemma ev_up {v : Set (Points A)} (s : v) (x : X.probeB (incl v) ℤ i) :
    X.evB ℚ i (incl v) s rfl (up v x) =
      (e s (modTor X i s (X.evB ℤ i (incl v) s rfl x))).1 := by
  refine Eq.trans ?_ (he s _).symm
  refine Eq.trans ?_ (X.castB_apply _ _ _ _ _).symm
  exact (X.postS_evB ..).symm

private lemma of_relative {z : ∀ s, ZLat X i s} (hz : OnPieces (Relative z)) :
    OnPieces (Locally X ℚ i (fun s => (e s (z s)).1)) := by
  obtain ⟨n, fin, u, cover, hu⟩ := hz
  refine ⟨n, fin, u, cover, fun j => ⟨(hu j).1, fun s hs => ?_⟩⟩
  obtain ⟨v, hv, x, hx⟩ := (hu j).2 s hs
  refine ⟨u j ∩ v, inter_mem self_mem_nhdsWithin hv,
    pull inter_subset_right (up v x), fun t => ?_⟩
  rw [ev_pull, ev_up e he, hx _ t.prop.1]

private lemma on_piece {u : Set (Points A)} [ContractibleSpace u]
    (good : Good X u) {z : ∀ s, ZLat X i s}
    (h : FromTotal X ℚ i (fun s => (e s (z s)).1) u) : Across z u u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨s⟩ : Nonempty u := inferInstance
  have g := good u (incl u) (fun t => t.property) s
  obtain ⟨b, hb⟩ : ∃ b, modTor X i s b = z s := mkQ_surjective _ _
  obtain ⟨x, hx⟩ := (g ℤ i).2 b
  have eqn : up u x = a := by
    apply (g ℚ i).1
    rw [ev_up e he, ha, hx, hb]
  refine ⟨x, fun t _ => (e t).injective (Subtype.ext ?_)⟩
  rw [← ev_up e he, eqn, ha]
end

private lemma extend_total {R : Type} [Ring R] (good : Good X univ)
    [StronglyLocallyContractibleSpace (Points A)]
    {u : Set (Points A)} [StronglyLocallyContractibleSpace u]
    (x : X.probeB (incl u) R i) :
    ∀ a ∈ u, ∃ v ∈ 𝓝 a, ∃ y, ∀ (t : v) (ht : (t : Points A) ∈ u),
      X.evB R i (incl v) t rfl y = X.evB R i (incl u) ⟨t, ht⟩ rfl x := by
  rintro a ha
  let s : u := ⟨a, ha⟩
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := (contractible_basis a).mem_iff.mp univ_mem
  obtain ⟨y, hy⟩ := (good v (incl v) (fun _ => trivial) ⟨a, mem_of_mem_nhds hv⟩ R i).2
    (X.evB R i (incl u) s rfl x)

  obtain ⟨w, ⟨hw, hw'⟩, hwv⟩ := (contractible_basis s).mem_iff.mp
    (show (Subtype.val ⁻¹' v) ∈ 𝓝 s from continuous_subtype_val.continuousAt hv)

  -- Both classes restrict alike to the small part w of the piece u.
  let p : C(w, u) := ⟨_, continuous_subtype_val⟩
  let q : C(w, v) :=
    ⟨fun t => ⟨t.val, hwv t.prop⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let f := (incl u).comp p
  have eqn : X.resB R i f (incl v) q (fun _ => rfl) y =
      X.resB R i f (incl u) p (fun _ => rfl) x := by
    apply (good w f (fun _ => trivial) ⟨s, mem_of_mem_nhds hw⟩ R i).1
    erw [Cell.evB_resB, Cell.evB_resB]
    exact hy
  have equal (t : w) := congrArg (X.evB R i f t rfl) eqn

  obtain ⟨b, hb, hbu⟩ := (mem_nhds_subtype ..).mp hw
  refine ⟨b ∩ v, inter_mem hb hv,
    X.resB R i (incl _) (incl v)
      ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ (fun _ => rfl) y,
    fun t ht => ?_⟩
  erw [Cell.evB_resB]
  let t' : w := ⟨⟨t.val, ht⟩, hbu t.prop.1⟩
  have key := equal t'
  erw [Cell.evB_resB, Cell.evB_resB] at key
  exact key

private lemma extend_piece (good : Good X univ)
    [StronglyLocallyContractibleSpace (Points A)]
    {u : Set (Points A)} [StronglyLocallyContractibleSpace u]
    {z : ∀ s, ZLat X i s} (h : Across z u u) :
    Ambient z u := by
  obtain ⟨x, hx⟩ := h
  rintro a ha
  obtain ⟨v, hv, y, hy⟩ := extend_total good x a ha
  exact ⟨v, hv, y, fun t ht => (congrArg (modTor X i t) (hy t ht)).trans (hx ⟨t,ht⟩ ht)⟩

variable [Algebra ℚ A]
  {pieces : Filter (Set (Points A))}

private lemma pieces_slc (h : Exact pieces) :
    ∀ᶠ (u : Set (Points A)) in pieces, StronglyLocallyContractibleSpace u := by
  obtain ⟨n, g, hg⟩ := h.coordsExist
  filter_upwards [h.cells g (h.generators g hg)] with u hu
  obtain ⟨d, e, -⟩ := hu.cell
  have : StronglyLocallyContractibleSpace (Fin d → ℝ) :=
    .of_bases (fun _ => Metric.nhds_basis_ball)
      (fun x r hr => (convex_ball x r).contractibleSpace (Metric.nonempty_ball.mpr hr))
  exact e.isOpenEmbedding.stronglyLocallyContractibleSpace

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with literal integral frames. -/
public theorem Exact.literal [Cell.HBFinite] (h : Exact pieces)
    (X : Cell (SchFT A)) (i : ℤ) :
    ∃ e, Agreement X i pieces e := by
  have keq (s : Points A) :
      Submodule.torsion ℤ (X.HB s ℤ i) = LinearMap.ker (X.castB s i ℤ ℚ) := by
    ext x
    rw [mem_torsion_iff, LinearMap.mem_ker, h.torsion]
    simp [Subtype.exists, Submonoid.smul_def, mem_nonZeroDivisors_iff_ne_zero]
  let e (s : Points A) : ZLat X i s ≃ₗ[ℤ] X.lattice s i :=
    (quotEquivOfEq _ _ (keq s)).trans (LinearMap.quotKerEquivRange _)
  have he (s : Points A) (x) : (e s (modTor X i s x)).1 = X.castB s i ℤ ℚ x := rfl
  refine ⟨e, he, ?_, ?_⟩

  · intro n z flat
    let c (s : Points A) := (z s).map (e s)
    let b (s : Points A) := (c s).extendOfIsLattice ℚ
    have bc (s j) : b s j = (e s (z s j)).1 := by simp [b, c]
    refine ⟨⟨b, ?_, ?_⟩, fun s j => (bc s j).symm⟩
    · intro s
      change Submodule.span ℤ (range (b s)) = X.lattice s i
      have : ⇑(b s) = _ := funext ((c s).extendOfIsLattice_apply ℚ)
      change ⇑(b s) = (X.lattice s i).subtype ∘ (c s) at this
      rw [this, range_comp, ← map_span, (c s).span_eq, Submodule.map_top, range_subtype]
    · intro j
      simp only [bc]
      exact (h.flat X ℚ i _).2.mpr (of_relative e he (flat j))

  · intro n F
    let z (s : Points A) :=
      ((F.b s).restrictScalars ℤ).map ((LinearEquiv.ofEq _ _ (F.integral s)).trans (e s).symm)
    have bc (s j) : (e s (z s j)).1 = F.b s j := by simp [z]
    have hz (j : n) : ∀ᶠ u in pieces, Across (fun s => z s j) u u := by
      filter_upwards [h.contractible, h.good X, (h.flat ..).1 (F.sect j)] with u hu g tot
      have := hu.2
      refine on_piece e he g ?_
      simp only [bc]
      exact tot
    refine ⟨z, bc, hz, fun g _ j => ?_⟩
    filter_upwards [pieces_slc h, hz j] with u hu using extend_piece g

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
end

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
open AlgebraicGeometry Set Filter Topology

variable {A : Type} [CommRing A]
  (X : Cell (SchFT A)) (R : Type) [Ring R] (i : ℤ)

/-- Section locally given by restrictions from neighborhoods in the ambient space. -/
def ExtendsLocally (x : ∀ s, X.HB s R i) (u : Set (Points A)) : Prop :=
  ∀ a ∈ u, ∃ v ∈ 𝓝 a, ∃ y, ∀ t : v, (t : Points A) ∈ u →
    X.evB R i (incl v) t rfl y = x t

lemma ExtendsLocally.locally (x : ∀ s, X.HB s R i) (u) (h : ExtendsLocally X R i x u) :
    Locally X R i x u := by
  intro a ha
  obtain ⟨v, hv, y, hy⟩ := h a ha
  refine ⟨u ∩ v, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hv),
    X.resB R i (incl _) (incl v)
      ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ (fun _ => rfl) y,
    fun t => ?_⟩
  erw [Cell.evB_resB]
  exact hy ⟨t, t.prop.2⟩ t.prop.1

/-- Zero on a piece. -/
lemma extendsLocally_zero (x : ∀ s, X.HB s R i) (u) (h : ∀ a ∈ u, x a = 0) :
    ExtendsLocally X R i x u :=
  fun _ _ => ⟨univ, univ_mem, 0, fun t ht => (map_zero _).trans (h t ht).symm⟩

/-- Eventual ambient local extension from a piece. Use with `Exact.flat`:
piecewise-flat sections from either convention (local neighborhoods
entirely within the piece; or ambient neighborhoods) are all covered,
and after partitioning even have ambient extension. -/
theorem Exact.extendsLocally [Algebra ℚ A] {pieces : Filter (Set (Points A))}
    [StronglyLocallyContractibleSpace (Points A)] (h : Exact pieces) (good : Good X univ) :
    ∀ᶠ u in pieces, ∀ x, FromTotal X R i x u → ExtendsLocally X R i x u := by
  filter_upwards [pieces_slc h] with u hu
  rintro x ⟨b, hb⟩ a ha
  obtain ⟨v, hv, y, hy⟩ := extend_total good b a ha
  exact ⟨v, hv, y, fun t ht => (hy t ht).trans (hb _)⟩

open CategoryTheory

/-- Also: closed pairs give closed embeddings of probe total spaces. -/
lemma probe_pair {S : Scheme.{0}} {X₁ X₂ : SFT S}
    {T : Type} [TopologicalSpace T] (e : C(T, S.pt ℂ))
    (f : X₁ ⟶ X₂) [IsClosedImmersion f.hom] :
    IsClosedEmbedding ((SFT.anProbe e).map f) := by
  let g : X₁.X.pt ℂ × T → X₂.X.pt ℂ × T := Prod.map f.hom.pt id
  have hg : IsClosedEmbedding g := f.hom.isClosedEmbedding_pt.prodMap .id
  let u : Set (X₂.X.pt ℂ × T) := {p | X₂.π.pt p.1 = e p.2}
  have h : {p : X₁.X.pt ℂ × T | X₁.π.pt p.1 = e p.2} = g ⁻¹' u := by
    ext p
    change (X₁.π.pt p.1 = _) ↔ (X₂.π.pt (f.hom.pt p.1) = e p.2)
    rw [← Scheme.pt.pt_comp, f.over]
  exact (hg.restrictPreimage u).comp (Homeomorph.setCongr h).isClosedEmbedding

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
end
