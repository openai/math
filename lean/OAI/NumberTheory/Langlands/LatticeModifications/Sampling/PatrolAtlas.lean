module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatrolStation
public import OAI.NumberTheory.Langlands.Plaque.Geo
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# A literal list of trials on archimedean plaques

A corollary about how to read `WallTest.HasList`, in case label space
has plaque geometry `G` (as for the adelic labels). By a transversal,
one obtains an atlas as below, using a countable set of actual
archimedean plaques with a finite list attached to each.

Moreover: observing on **any** local piece — labels on an
archimedean footprint, native centers in bounded range — one
indeed sees a finite list, with the same trials as the label
varies on a Jordan piece, and this is via only finitely many
possible sources, each also obtained by Jordan chopping.

No a.e. qualifications.
-/

open OAI.Topology.Langlands

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open _root_.MeasureTheory Set MulOpposite _root_.Topology Filter Plaque

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

structure Folio (G : Geo J D H) (X : Type) where
  Page : Type
  [countable : Countable Page]
  foot : Page → G.Foot
  trial : Page → Finset X

attribute [instance] Folio.countable

variable {G : Geo J D H} {X : Type} [SMul J X]

namespace Folio

/-- Transport relation at actual labels. -/
def Across (a : G.Foot) (d : D) (g : J) : Prop :=
  ∃ y ∈ a.trace, G.Blur (op g • d) y

variable (L : Folio G X)

/-- All offered trial centers at a label: simply use all transports. -/
def offers (d : D) : Set X :=
  { y | ∃ i g, Across (L.foot i) d g ∧ ∃ x ∈ L.trial i, g • x = y }

/-- Integrated count on one page — number of trials times plaque Haar area. -/
def cost (i : L.Page) : ℝ := (L.trial i).card * (L.foot i).area

/-- The plaque parameters at which this page is seen via this transport. -/
def patch (b : G.Foot) (i : L.Page) (g : J) : Set H :=
  { h | h ∈ b.mask ∧ Across (L.foot i) (G.shift b.base h) g }

end Folio

namespace Folio

variable (L : Folio G X)

/-- All transports seen from a bounded piece. Thus if this is finite and
all patches are Jordan, we have a finite list on the piece: each page and
transport contributes a constant list (those of its transported trials
landing in `Z`) on the corresponding Jordan patch. Exact, not a.e. -/
def seen (b : G.Foot) (Z : Set X) : Set (L.Page × J) :=
  { p | (L.patch b p.1 p.2).Nonempty ∧ ∃ x ∈ L.trial p.1, p.2 • x ∈ Z }

structure Local : Prop where
  finite (b : G.Foot) {Z : Set X} : BoundedPiece J Z → (L.seen b Z).Finite
  jordan (b i g) : IsJordan G.ν (L.patch b i g)

end Folio

variable {P : Plaques J D}

namespace WallTest

structure FolioWorks (T : WallTest P X) (ξ ε c d j : ℝ) (L : Folio G X) : Prop where
  lists : L.Local
  count : ∃ N : ℝ, HasSum L.cost N ∧ j ^ T.dim * N ≤ (1 + ε)*T.I
  safety : ∀ a, ∀ x ∈ L.offers a, T.safe (P.diagram a) x c
  success {ι : Type} (a : ι → D) (b : EReal) (u : ι → X → EReal) (F : ℝ) :
    (∀ i, T.admissible (P.diagram (a i)) b (u i)) →
    min b (⨅ i, ⨅ x, u i x) = F →
    ↑(F + ξ : ℝ) < b →
    ∃ i, ∃ x ∈ L.offers (a i),
      Tested c d j (F+ξ) (fun s => sInf (u i '' T.ball x s))

end WallTest

/-- Transversal interface. Also useful for plaque events with measures
completed on null sets. -/
structure Foliated (G : Geo J D H) : Prop where
  vol_pos {K : Subgroup J} : IsCO K → 0 < G.vol.real K
  small_tube {K : Subgroup J} : IsCO K → ∀ a : G.Foot, G.Small (a.tube K)
  tube_eq {K : Subgroup J} : IsCO K → ∀ {a : G.Foot}, a.Reads K →
    G.μ.real (a.tube K) = a.area * G.vol.real K
  split {K : Subgroup J} {s : Set D} :
    IsCO K → G.Large s → Plaques.Fixed K s →
    ∃ f : ℕ → G.Foot,
      (∀ n, (f n).Reads K) ∧
      Pairwise (fun i j => Disjoint ((f i).tube K) ((f j).tube K)) ∧
      LocallyFinite (fun n => (f n).tube K) ∧ ⋃ n, (f n).tube K = s

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open _root_.MeasureTheory Set MulOpposite _root_.Topology Filter Plaque

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]

section
variable [IsTopologicalGroup J] [T2Space D]
  [Group H] [IsTopologicalGroup H] [MeasurableMul H]
variable {G : Geo J D H} {X : Type} [SMul J X] {P : Plaques J D}
variable (ok : G.OK)

set_option linter.unusedSectionVars false

namespace Folio
include ok

lemma across_shift (a : G.Foot) (d h g) :
    Across a (G.shift d h) g ↔
      ∃ t ∈ a.mask, ∃ v, G.view d (h * t⁻¹,g,v) = a.base := by
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,v,e⟩
    refine ⟨t,ht,v,?_⟩
    change G.view d (h,g,v) = _ at e
    apply_fun (G.view · (t⁻¹,1,1)) at e
    refine Eq.trans ?_ (ok.view_one _)
    simpa [← ok.as_shift,ok.act] using! e
  · rintro ⟨t,ht,v,e⟩
    refine ⟨_,⟨t,ht,rfl⟩,v,?_⟩
    change G.view d (h,g,v) = _
    simp [← ok.as_shift,← e,ok.act]

lemma across_iff (a : G.Foot) {d k g v}
    (e : G.view d (k,g,v) = a.base) (h) :
    Across a (G.shift d h) g ↔ k⁻¹ * h ∈ a.mask := by
  rw [across_shift ok]
  constructor
  · rintro ⟨t,ht,w,eq⟩
    have hh : k⁻¹ * (h * t⁻¹) = 1 :=
      (ok.free_offset a.base _ (v⁻¹*w) (by
        simpa [ok.act,← e] using eq)).1
    rw [← mul_assoc, mul_inv_eq_one] at hh
    rwa [hh]
  · intro hh
    exact ⟨_,hh,v,by simpa⟩

lemma jordan (L : Folio G X) (b i g) : IsJordan G.ν (L.patch b i g) := by
  rcases (L.patch b i g).eq_empty_or_nonempty with e|⟨h,-,ha⟩
  · exact e.symm ▸ IsJordan.empty
  obtain ⟨t,-,v,e⟩ := (across_shift ok _ _ _ _).mp ha
  simp_rw [patch, across_iff ok _ e]
  let f := ((h * t⁻¹)⁻¹ * ·)
  let m := (L.foot i).mask
  have hc : Continuous f := continuous_const.mul continuous_id
  let := ok.isHaarMeasure
  have p : MeasurePreserving f G.ν G.ν := measurePreserving_mul_left _ _
  change IsJordan _ ((b.mask : Set H) ∩ f ⁻¹' m)
  apply b.mask.property.inter_reg
  refine ⟨m.property.measurableSet.preimage p.measurable, ?_⟩
  apply measure_mono_null (hc.frontier_preimage_subset _)
  exact (p.measure_preimage (NullMeasurableSet.of_null m.property.null)).trans m.property.null

lemma finite_frames (d d' : D) {C : Set G.Frame} (hc : IsCompact C) :
    (C ∩ {f | G.view d f = d'}).Finite := by
  apply (hc.inter_right (isClosed_eq (ok.continuous_view d) continuous_const)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro f hf
  obtain ⟨U,u,i,-⟩ := (ok.law d).law f
  refine ⟨_,isOpen_interior,Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr u,hf⟩)⟩
  rintro f' ⟨h,-,e⟩
  exact i (interior_subset h) (mem_of_mem_nhds u) (e.trans hf.2.symm)

open scoped Pointwise in
lemma finite_across (a b : G.Foot) {C : Set J} (hc : IsCompact C) :
    {g ∈ C | ∃ h ∈ b.mask, Across a (G.shift b.base h) g}.Finite := by
  let := ok.compact
  have hx := b.mask.property.compact.mul a.mask.property.compact.inv
  have hf := finite_frames ok b.base a.base (hx.prod (hc.prod isCompact_univ))
  apply (hf.image fun f => f.2.1).subset
  rintro g ⟨hg,h,hh,ha⟩
  obtain ⟨t,ht,v,e⟩ := (across_shift ok _ _ _ _).mp ha
  exact ⟨(h * t⁻¹, g, v),⟨⟨Set.mul_mem_mul (subset_closure hh) (inv_mem_inv.mpr (subset_closure ht)),
    hg,trivial⟩,e⟩,rfl⟩

lemma Across.tube {a : G.Foot} {d g}
    (h : Across a d g) (K : Subgroup J) : op g • d ∈ a.tube K :=
  (ok.tube_iff_blur _ _).mpr ⟨1,K.one_mem,by simpa [Across] using h⟩

end Folio

open Folio

structure Sheaf (G : Geo J D H) (r : PlaqueRoot P) where
  foot : ℕ → G.Foot
  loc : LocallyFinite (fun n => (foot n).tube r.K)
  union : ⋃ n, (foot n).tube r.K = r.S
  cost : HasSum (fun n => (foot n).area) (G.μ.real r.S / G.vol.real r.K)

include ok in
lemma sheaf (F : Foliated G) (r : PlaqueRoot P) (l : G.Large r.S) : Nonempty (Sheaf G r) := by
  have co : IsCO r.K := ⟨r.compactK, r.openK⟩
  obtain ⟨f,rds,dis,loc,union⟩ := F.split co l r.fixed
  refine ⟨⟨f,loc,union,?_⟩⟩
  let := ok.prob
  have eq : G.μ r.S = ∑' n, G.μ ((f n).tube r.K) := by
    rw [← union]
    exact measure_iUnion dis (fun n => (F.small_tube co (f n)).measurableSet)
  have h : HasSum (fun n => G.μ.real ((f n).tube r.K)) (G.μ.real r.S) := by
    unfold Measure.real
    rw [eq,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    apply ENNReal.hasSum_toReal
    rw [← eq]
    exact measure_ne_top _ _
  refine (h.div_const _).congr_fun fun n => ?_
  rw [F.tube_eq co (rds n), mul_div_cancel_right₀ _ (F.vol_pos co).ne']

namespace Sheaf
variable {r : PlaqueRoot P} (S : Sheaf G r)
include ok

lemma occ {n d g} (h : Across (S.foot n) d g) : g ∈ r.occ (P.diagram d) := by
  rw [r.mem_occ_diagram, ← S.union]
  exact mem_iUnion.mpr ⟨_,h.tube ok r.K⟩

lemma meets (d) : r.Meets (P.diagram d) {g | ∃ n, Across (S.foot n) d g} := by
  intro g h
  rw [r.mem_occ_diagram, ← S.union] at h
  obtain ⟨n,m⟩ := mem_iUnion.mp h
  obtain ⟨k,hk,a⟩ := (ok.tube_iff_blur _ _).mp m
  exact ⟨k,hk,n,by rwa [Across,op_mul,mul_smul]⟩

lemma finite (b : G.Foot) {C : Set J} (hc : IsCompact C) :
    {p : ℕ × J | p.2 ∈ C ∧
      ∃ h ∈ b.mask, Across (S.foot p.1) (G.shift b.base h) p.2}.Finite := by
  let := ok.compact
  have hi := (b.mask.property.compact.prod (hc.prod isCompact_univ)).image
    (ok.continuous_view b.base)
  have hf := (S.loc.finite_nonempty_inter_compact hi).biUnion fun n _ =>
    (finite_across ok (S.foot n) b hc).image (Prod.mk n)
  apply hf.subset
  rintro ⟨n,g⟩ ⟨hg,h,m,a⟩
  refine mem_iUnion₂.mpr ⟨n,⟨_,a.tube ok r.K,?_⟩,g,⟨hg,h,m,a⟩,rfl⟩
  exact ⟨(h,g,1),⟨subset_closure m,hg,trivial⟩,ok.blur_one _⟩

end Sheaf

variable (A : Patrol P X) (S : ∀ i, Sheaf G (A.plaque i))

def folio : Folio G X where
  Page := A.Root × ℕ
  foot i := (S i.1).foot i.2
  trial i := A.trial i.1

include ok in
lemma folio_local : (folio A S).Local := by
  refine ⟨?_,jordan ok _⟩
  intro b Z hZ
  choose C hc mem using hZ
  have hf := finite_iUnion (fun i : A.Root => (A.trial i).finite_toSet.biUnion fun x _ =>
    ((S i).finite ok b (hc x)).image (fun p => (((i,p.1) : (folio A S).Page),p.2)))
  apply hf.subset
  rintro ⟨⟨i,n⟩,g⟩ ⟨m,x,hx,hg⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,hx,(n,g),⟨mem x g hg,m⟩,rfl⟩⟩

lemma folio_cost {w : PlaqueRoot P → ℝ} (hw : ∀ r, w r = G.μ.real r.S / G.vol.real r.K) :
    HasSum (folio A S).cost (A.total w) := by
  let f : A.Root × ℕ → ℝ := (folio A S).cost
  have h (i) : HasSum (fun n => f (i,n)) ((A.trial i).card * w (A.plaque i)) := by
    rw [hw]
    exact (S i).cost.mul_left _
  have hf : Summable f := by
    apply (summable_prod_of_nonneg _).mpr
    · exact ⟨fun i => (h i).summable,(hasSum_fintype _).summable⟩
    · exact fun i => mul_nonneg (Nat.cast_nonneg _) (Geo.Foot.area_nonneg _)
  have eq : ∑' i, f i = A.total w := by
    rw [hf.tsum_prod,tsum_fintype]
    exact Finset.sum_congr rfl (fun i _ => (h i).tsum_eq)
  rw [← eq]
  exact hf.hasSum

namespace WallTest
include ok
variable {T : WallTest P X}

/-- Literal plaque-list conclusion of the sampling theorem. -/
public theorem HasList.filed (file : Foliated G) {ξ ε c d j : ℝ} (h : T.HasList ξ ε c d j)
    (l : ∀ s ∈ P.large, G.Large s)
    (hw : ∀ r, T.wt r = G.μ.real r.S / G.vol.real r.K) :
    ∃ L : Folio G X, T.FolioWorks ξ ε c d j L := by
  obtain ⟨A,w⟩ := h
  let S i := (sheaf ok file _ (l _ (A.plaque i).large)).some
  refine ⟨Sampling.folio A S,folio_local ok A S,⟨_,folio_cost A S hw,w.count⟩,?_,?_⟩
  · rintro a _ ⟨⟨i,n⟩,g,cross,x,m,rfl⟩
    exact w.safety _ i x m g ((S i).occ ok (n := n) cross)
  · intro _ a b u F adm hF room
    obtain ⟨k,hit⟩ := w.success (P.diagram ∘ a) b u F adm hF room
    obtain ⟨i,g,⟨n,cross⟩,-,x,m,t⟩ := hit _ fun i => (S i).meets ok (a k)
    exact ⟨k,_,⟨(i,n),g,cross,x,m,rfl⟩,t⟩

end WallTest
end

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [Group H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]
variable {G : Geo J D H} {X : Type} [SMul J X] {P : Plaques J D}
variable (ok : G.OK)
include ok

private lemma foliated : Foliated G where
  vol_pos := ok.vol_pos
  small_tube := ok.small_tube
  tube_eq := ok.tube_eq
  split co l fix := by
    obtain ⟨f,rds,-,more⟩ :=
      ok.countable_tubes co l fix (fun _ => univ) (fun _ => univ_mem)
    exact ⟨f,rds,more⟩

namespace WallTest
variable {T : WallTest P X}

/-- Literal plaque-list conclusion of the sampling theorem. -/
public theorem HasList.folio {ξ ε c d j : ℝ} (h : T.HasList ξ ε c d j)
    (l : ∀ s ∈ P.large, G.Large s)
    (hw : ∀ r, T.wt r = G.μ.real r.S / G.vol.real r.K) :
    ∃ L : Folio G X, T.FolioWorks ξ ε c d j L :=
  h.filed ok (foliated ok) l hw

end WallTest
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
