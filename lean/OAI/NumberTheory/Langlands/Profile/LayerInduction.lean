module

public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-!
# Subdividing profiles

A cell can be subdivided into cells arbitrarily small with respect to any
measurable tags in a compact set. A profile can be approximated by the
disjoint union of layers strictly below it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

namespace Cell

lemma subdivide {U : Cell G} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {tag : TimeGroup G → X} (ht : Measurable tag)
    {K : Set X} (hk : IsCompact K) (hu : Set.MapsTo tag U K)
    (P : Cell G → Prop) (empty : P ⊥)
    (glue : ∀ V W : Cell G, V ≤ U → W ≤ U →
      Disjoint (V : Set (TimeGroup G)) W → P V → P W → P (V ⊔ W))
    (small : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ V ≤ U, Set.MapsTo tag V s → P V) :
    P U := by
  let Q (t : Set X) := ∃ s, t ⊆ s ∧ MeasurableSet s ∧
    ∀ V ≤ U, Set.MapsTo tag V s → P V
  suffices Q K by
    obtain ⟨s,h,_,p⟩ := this
    exact p U le_rfl fun y hy => h (hu hy)
  refine hk.induction_on (p := Q) ?_ ?_ ?_ ?_
  · refine ⟨∅,le_rfl,MeasurableSet.empty,fun V _ h => ?_⟩
    have hV : V ≤ ⊥ := fun _ hy => (h hy).elim
    rwa [le_bot_iff.mp hV]
  · rintro a b hab ⟨s,h,k⟩
    exact ⟨s,hab.trans h,k⟩
  · rintro a b ⟨s,h,hs,p⟩ ⟨t,k,hb,q⟩
    refine ⟨s ∪ t,Set.union_subset_union h k,hs.union hb,fun V hv ht' => ?_⟩
    let W := V.subcell (V.measurableSet.inter (ht hs)) Set.inter_subset_left
    let Z := V.subcell (V.measurableSet.diff (ht hs)) Set.sdiff_subset
    have hw : W ≤ U := fun _ hy => hv hy.1
    have hz : Z ≤ U := fun _ hy => hv hy.1
    have e : W ⊔ Z = V := SetLike.coe_injective (Set.inter_union_sdiff ..)
    rw [← e]
    exact glue W Z hw hz (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
      (p W hw fun _ hy => hy.2)
      (q Z hz fun _ hy => (ht' hy.1).resolve_left hy.2)
  · intro x hx
    obtain ⟨s,hs,p⟩ := small x hx
    exact ⟨interior s,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hs),
      _,le_rfl,isOpen_interior.measurableSet,
      fun V hv h => p V hv fun _ hy => interior_subset (h hy)⟩

end Cell

def suppCell (f : Profile G) : Cell G :=
  ⟨Function.support f, measurableSet_support f.measurable, f.hasCompactSupport⟩

variable {f g : Profile G}

lemma mem_suppCell {z : TimeGroup G} : z ∈ f.suppCell ↔ 0 < f z :=
  (f.nonneg z).lt_iff_ne'.symm

lemma suppCell_le (h : f ≤ g) : f.suppCell ≤ g.suppCell :=
  fun _ hz => mem_suppCell.mpr ((mem_suppCell.mp hz).trans_le (h _))

lemma suppCell_sup (f g : Profile G) :
    (f ⊔ g).suppCell = f.suppCell ⊔ g.suppCell := by
  ext z
  change _ ↔ z ∈ f.suppCell ∨ z ∈ g.suppCell
  rw [mem_suppCell, mem_suppCell, mem_suppCell, sup_apply, lt_sup_iff]

lemma suppCell_zero : (0 : Profile G).suppCell = ⊥ :=
  le_bot_iff.mp fun _ h => (h rfl).elim

lemma suppCell_layer (U : Cell G) {t : ℝ} (ht : 0 < t) : (U.layer t).suppCell = U :=
  le_antisymm (U.support_layer t)
    (fun _ hz => mem_suppCell.mpr (ht.trans_eq (Cell.layer_mem' hz ht.le).symm))

section Induction

variable (f) (P : Profile G → Prop) (empty : P 0)
  (glue : ∀ g h, g ≤ f → h ≤ f → Disjoint (Function.support g) (Function.support h) →
    P g → P h → P (g ⊔ h))
  (layer : ∀ (U : Cell G) (t a : ℝ), 0 < t → t < a → (∀ z ∈ U, a ≤ f z) → P (U.layer t))

include empty glue layer

lemma approx_layer_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ g ≤ f, f ≤ g + f.suppCell.layer ε ∧ P g := by
  let Q (U : Cell G) := ∃ g ≤ f, g.suppCell ≤ U ∧ (∀ z ∈ U, f z ≤ g z + ε) ∧ P g
  suffices Q f.suppCell by
    obtain ⟨g,hgf,_,he,hg⟩ := this
    refine ⟨g,hgf,fun z => ?_,hg⟩
    by_cases hz : z ∈ f.suppCell
    · rw [add_apply, Cell.layer_mem' hz hε.le]
      exact he z hz
    · exact (le_of_not_gt (mt mem_suppCell.mpr hz)).trans (nonneg_apply ..)
  obtain ⟨C,hC⟩ := f.bdd
  have hu : Set.MapsTo f f.suppCell (Set.Icc 0 C) :=
    fun z _ => ⟨f.nonneg _, by simpa only [norm_apply] using hC z⟩
  apply Cell.subdivide f.measurable isCompact_Icc hu Q
  · exact ⟨0,bot_le,suppCell_zero.le,fun _ hz => hz.elim,empty⟩
  · rintro U V _ _ hd ⟨g,hg,hU,e,p⟩ ⟨h,hh,hV,e',q⟩
    refine ⟨g ⊔ h,sup_le hg hh, (suppCell_sup ..).le.trans (sup_le_sup hU hV), ?_,
      glue g h hg hh (hd.mono hU hV) p q⟩
    rintro z (hz|hz)
    · exact (e z hz).trans (add_le_add_left le_sup_left _)
    · exact (e' z hz).trans (add_le_add_left le_sup_right _)
  · intro x _
    refine ⟨Set.Ioo (x-ε/3) (x+ε/3), Ioo_mem_nhds (by linarith) (by linarith), fun U _ h => ?_⟩
    rcases lt_or_ge 0 (x-ε/2) with ht|ht
    · have ha (z) (hz : z ∈ U) : x - ε/3 ≤ f z := (h hz).1.le
      have hta : x - ε/2 < x - ε/3 := by linarith
      refine ⟨U.layer _, Cell.layer_le.mpr fun z hz => hta.le.trans (ha z hz),
        (suppCell_layer U ht).le, fun z hz => ?_, layer U _ _ ht hta ha⟩
      rw [Cell.layer_mem' hz ht.le]
      linarith only [hε, (h hz).2]
    · refine ⟨0,bot_le,suppCell_zero.le.trans bot_le,fun z hz => ?_,empty⟩
      rw [zero_apply]
      linarith only [hε, ht, (h hz).2]

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma approx_layer {ε : ℝ} (hε : 0 < ε) : ∃ g ≤ f, dist g f < ε ∧ P g := by
  obtain ⟨t,ht,h⟩ : ∃ t > (0 : ℝ), f.suppCell.size * t < ε := by
    have hs := f.suppCell.size_nonneg
    exact ⟨ε / (f.suppCell.size + 1), by positivity, by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith⟩
  obtain ⟨g,hg,k,p⟩ := f.approx_layer_uniform P empty glue layer ht
  refine ⟨g,hg,?_,p⟩
  rw [dist_of_le hg, sub_lt_iff_lt_add']
  refine (mass_le_mass k).trans_lt ?_
  rw [mass_add, Cell.mass_layer _ ht.le]
  exact add_lt_add_right h _

lemma layer_induction (closed : IsClosed {g | P g}) : P f := by
  change f ∈ {g | P g}
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,_,h,p⟩ := f.approx_layer P empty glue layer hε
  exact ⟨g,p,dist_comm f g ▸ h⟩

end Induction

/-! Bookkeeping during layer induction. -/

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma Cell.size_bot : (⊥ : Cell G).size = 0 :=
  measureReal_empty

lemma Cell.size_le {U V : Cell G} (h : U ≤ V) : U.size ≤ V.size :=
  measureReal_mono h V.measure_lt_top.ne

lemma Cell.size_sup {U V : Cell G} (h : Disjoint (U : Set (TimeGroup G)) V) :
    (U ⊔ V).size = U.size + V.size :=
  measureReal_union h V.measurableSet U.measure_lt_top.ne V.measure_lt_top.ne

lemma mass_sup_of_disjoint (h : Disjoint (Function.support f) (Function.support g)) :
    (f ⊔ g).mass = f.mass + g.mass := by
  have e : f ⊓ g = 0 := by
    apply le_bot_iff.mp
    intro z
    by_contra! hc
    obtain ⟨hf,hg⟩ := lt_inf_iff.mp hc
    exact Set.disjoint_left.mp h hf.ne' hg.ne'
  rw [← mass_sup_add_mass_inf, e, mass_zero, add_zero]

end OAI.NumberTheory.Langlands.Profile
