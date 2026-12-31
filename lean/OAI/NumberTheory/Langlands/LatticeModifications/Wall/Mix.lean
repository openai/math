module

import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.AG.EO.Split

/-!
# Two-color additivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

open palette locus

variable {R : Roster} {S : Shape R}

lemma restricted_arr {X Y : Space R.k}
    {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {l m : ℕ∞}
    {P : Reframe l q} {Q : Reframe m r}
    {f g : X ⟶ Y} (hf : P.Equivariant Q f) (hg : P.Equivariant Q g)
    {Z : Space R.k} (i : Z ⟶ X) (e : i ≫ f = i ≫ g) :
    (P.gd.restrictMap i).arr ≫ hf.map.arr = (P.gd.restrictMap i).arr ≫ hg.map.arr := by
  have src : ((P.gd.restrictMap i).arr ≫ hf.map.arr) ≫ Q.gd.src =
      ((P.gd.restrictMap i).arr ≫ hg.map.arr) ≫ Q.gd.src := by
    exact (((P.gd.restrictMap i).trans hf.map).square_src).trans
      ((congrArg _ e).trans ((P.gd.restrictMap i).trans hg.map).square_src.symm)
  ext A x : 2
  apply Reframe.Arrow.ext
  · exact congrArg (fun k => k.app x) src
  · rfl

namespace Eon.Valid

variable [ReelBase R] {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

abbrev swatch (b : Bool) : Set (h.reed i Bool).Y.Pt :=
  palette.support (h.project i) b

lemma swatch_fold {b : Bool} (c : Bool → Option Unit)
    (hc : ∀ d, c d = some () ↔ d = b) :
    ptMap (h.fold i c).f ⁻¹' h.band i Unit = h.swatch i b := by
  apply Subset.antisymm
  · apply preimage_cap_subset
    intro A hA y z _ hy p
    obtain ⟨d,hd,e⟩ := (h.picked_fold i c hA ..).mp hy
    obtain rfl := (hc d).mp e
    exact hd.support p
  · suffices ptMap (𝟙 _) ⁻¹' h.swatch i b ⊆ ptMap (h.fold i c).f ⁻¹' h.band i Unit by
      intro x hx
      apply this
      simpa
    apply preimage_support_subset
    intro A hA y z hy p
    have f := (h.picked_fold i c hA y z ()).mpr ⟨b,hy,(hc b).mpr rfl⟩
    rw [mem_preimage, ptMap_point]
    exact f.cap p

lemma fold_off {b : Bool} {c d : Bool → Option Unit} (e : c b = d b) :
    incl ((h.swatch i (!b))ᶜ) ≫ (h.fold i c).f =
      incl ((h.swatch i (!b))ᶜ) ≫ (h.fold i d).f := by
  apply hom_ext_picked
  · ext A x
    exact ((h.fold i c).base _).trans ((h.fold i d).base _).symm
  · intro A hA y z j
    rw [comp_app, comp_app, h.picked_fold i c hA, h.picked_fold i d hA]
    refine exists_congr fun v => and_congr_right fun pick => ?_
    have : v = b := by
      by_contra ne
      have vv : v = !b := by cases v <;> cases b <;> first | rfl | contradiction
      let := hA.toField
      have hm := mem (point y ⊥)
      rw [ptMap_point] at hm
      subst v
      exact hm (pick.support _)
    rw [this, e]

lemma swatch_support (b : Bool) :
    EO.Support (h.reed i Bool).act.gd (h.swatch i b) := by
  let c : Bool → Option Unit := fun x => if x = b then some () else none
  exact (h.band_support i Unit).pull (h.fold i c).eqv.map (h.swatch_fold i c (by simp [c]))

lemma dyes_empty :
    ptMap (h.fold i (fun _ : Bool => none)).f ⁻¹' h.band i Unit = ∅ := by
  apply subset_empty_iff.mp
  apply preimage_cap_subset
  intro A hA y z a hy p
  obtain ⟨_,_,eq⟩ := (h.picked_fold i _ hA ..).mp hy
  contradiction

omit [ReelBase R] in
lemma swatch_sep (z) (hz : z ∈ h.band i Bool) :
    z ∈ h.swatch i true ↔ z ∉ h.swatch i false := by
  constructor
  · exact fun hz hz' => disjoint_left.mp
      (disjoint_support (h.project i) (by decide : true ≠ false)) hz hz'
  · intro hn
    obtain ⟨_ | _, hb⟩ := mem_iUnion.mp hz
    · exact False.elim (hn hb)
    · exact hb

variable [ChowBM R.k] [Biv (Space R.k)]

abbrev dyes (c : Bool → Option Unit) :=
  EO.pullLE (h.fold i c).eqv.map (h.fold_band i c)

lemma dyes_none [BMLaws (Space R.k)] [CycleAPI R.k] (x) :
    h.dyes i (fun _ => none) x = 0 := by
  exact EO.pullLE_zero _ _ (h.dyes_empty i) _

lemma dyes_observe [BMLaws (Space R.k)] [CycleAPI R.k]
    {c d : Bool → Option Unit} {b : Bool} (e : c b = d b) (x) :
    EO.observe (h.swatch i (!b))ᶜ (h.dyes i c x) =
      EO.observe (h.swatch i (!b))ᶜ (h.dyes i d x) := by
  have off := h.fold_off i e
  refine EO.observe_eq (h.band_support i _) (h.band_support i _) _ _
    (.ofEq off ?_) _
  exact restricted_arr (h.fold i c).eqv (h.fold i d).eqv _ off

lemma dyes_add [Orientation R.k] [FlatAPI R.k] [FlatCyclesAPI R.k]
    [ProjLineAPI R.k] [CycleRelAPI R.k]
    {c d e : Bool → Option Unit}
    (cd : c false = d false) (ce : c true = e true)
    (dz : d true = none) (ez : e false = none) (x) :
    h.dyes i c x = h.dyes i d x + h.dyes i e x := by
  refine EO.observe_pair (h.band_support i Bool) (h.swatch_support i (!false))
    (h.swatch_support i (!true)) ?_ ?_ ?_
  · exact h.swatch_sep i
  · rw [map_add]
    rw [h.dyes_observe i cd, h.dyes_observe i (d := fun _ => none) ez, h.dyes_none, map_zero,
      add_zero]
  · rw [map_add]
    rw [h.dyes_observe i ce, h.dyes_observe i (d := fun _ => none) dz, h.dyes_none, map_zero,
      zero_add]

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
