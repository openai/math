module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mix
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LugInk

/-!
# Additivity after twist
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint locus

variable {R : Roster} [ReelBase R] {S : Shape R} {a l : ℕ} {q : Eon}
  (Z : Lug S l) (h : q.Valid S a) (i : R.I) (k : l ≤ q.l)

namespace Lug

abbrev swatch (b : Bool) :=
  ptMap (Z.view h i k Bool).f ⁻¹' h.swatch i b

lemma swatch_support (b : Bool) :
    EO.Support (Z.node h i k Bool).gd (Z.swatch h i k b) :=
  (h.swatch_support i b).preimage (Z.view h i k Bool).map

lemma ink_off {b : Bool} {c d : Bool → Option Unit} (e : c b = d b) :
    incl (Z.swatch h i k (!b))ᶜ ≫ (Z.ink h i k c).f =
      incl (Z.swatch h i k (!b))ᶜ ≫ (Z.ink h i k d).f := by
  apply (Z.twist_pullback (r := h.reed i Unit) k).hom_ext
  · rfl
  let f := (Z.view h i k Bool).f
  let u := (h.swatch i (!b))ᶜ
  change incl _ ≫ f ≫ (h.fold i c).f = incl _ ≫ f ≫ (h.fold i d).f
  have pp : incl (Z.swatch h i k (!b))ᶜ ≫ f = locus.preMap f u ≫ incl _ :=
    (locus.pb f u).w
  exact (congrArg (· ≫ _) pp).trans ((congrArg (locus.preMap f u ≫ ·)
    (h.fold_off i e)).trans (congrArg (· ≫ _) pp.symm))

variable [ChowBM R.k] [Biv (Space R.k)] [BMLaws (Space R.k)] [CycleAPI R.k]

lemma ink_observe {b : Bool} {c d : Bool → Option Unit} (e : c b = d b) (x) :
    EO.observe (Z.swatch h i k (!b))ᶜ ((Z.ink h i k c).pull x) =
      EO.observe (Z.swatch h i k (!b))ᶜ ((Z.ink h i k d).pull x) := by
  have off := Z.ink_off h i k e
  apply EO.observe_eq (Z.node h i k Unit).support (Z.node h i k Bool).support
  exact .ofEq off (restricted_arr (Z.swivel_equivariant (h.fold i c) k k)
    (Z.swivel_equivariant (h.fold i d) k k) _ off)

lemma ink_none (x : (Z.node h i k Unit).E) :
    (Z.ink h i k (fun _ : Bool => none)).pull x = 0 := by
  apply EO.pullLE_zero
  apply subset_empty_iff.mp
  intro y hy
  change ptMap _ (ptMap (Z.swivel _ _ _) _) ∈ h.band i Unit at hy
  rw [← ptMap_comp, Z.swivel_map, ptMap_comp, ← mem_preimage, h.dyes_empty] at hy
  exact hy

end Lug

variable (R)

lemma lugInk [ChowBM R.k] [Biv (Space R.k)]
    [Orientation R.k] [FlatAPI R.k] [FlatCyclesAPI R.k]
    [ProjLineAPI R.k] [CycleRelAPI R.k] :
    LugInk R where
  mix Z h i k _ _ _ cd ce dz ez x := by
    apply EO.observe_pair (Z.node h i k Bool).support
      (Z.swatch_support h i k (!false)) (Z.swatch_support h i k (!true))
    · intro z hz
      exact h.swatch_sep i _ hz
    · rw [map_add, Z.ink_observe _ _ _ cd, Z.ink_observe _ _ _ (d := fun _ => none) ez,
        Z.ink_none, map_zero, add_zero]
    · rw [map_add, Z.ink_observe _ _ _ ce, Z.ink_observe _ _ _ (d := fun _ => none) dz,
        Z.ink_none, map_zero, zero_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
