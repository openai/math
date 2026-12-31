module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Nick
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Graft
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-!
# Generation by tiny perturbation of a tile
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

open Space Set TopologicalSpace

namespace Policy

variable {L : B.Line i}

private def Residual (L : B.Line i) (ε : ℝ) (Z : Set (B.M i).special.space.Pt) : Prop :=
  (B.M i).special.gd.Stable Z ∧
  ∃ j, ∃ f ∈ B.moves i j, ∃ a t A, B.Jamb j a ∧ t < ε ∧ (∀ s, a s ≤ t) ∧
    A ⊆ ptMap f.sp ⁻¹' Z ∧ EPicR.Shade (-B.toll j a) A ∧
    Glow (EPicR.pull f.map L - B.toll j a) Aᶜ

variable (p : B.Policy)
include p

private lemma start (L : B.Line i) {ε : ℝ} (pos : 0 < ε) : Residual L ε univ := by
  refine ⟨(B.M i).special.gd.stable_univ,i,_,p.id i,0,0,univ,p.jamb_zero i,
    pos,fun _ => le_rfl,subset_univ _,?_,?_⟩
  · rw [show B.toll i 0 = _ from p.toll_const i 0,neg_zero]
    exact .zero
  · rw [compl_univ]; exact .empty _

variable [ChartDimAPI R.k]

lemma tiling_base (i : B.I) : (B.M i).special.gd.TileBase :=
  (p.day i).airy.tileBase (p.day i).chart

variable [GD.TileAPI R.k] [ProperDescent R.k] {ε : ℝ}

private lemma smaller (r : (B.M i).special.gd.Tile L)
    {Z} (res : Residual L ε Z) (c : IsClosed Z) (ne : Z.Nonempty) :
    ∃ Z', IsClosed Z' ∧ Z' ⊂ Z ∧ Residual L ε Z' := by
  obtain ⟨s,j,f,hf,a,t,A,ha,lt,lo,sub,debt,lit⟩ := res
  obtain ⟨Z',s',c',lt',u⟩ := bud r (p.tiling_base _) s c ne
  -- graft a section separating off the drop Z \ Z'
  have w := graft f.map (p.tiling_base _) r.rational s c sub u debt
  rw [← sub_eq_add_neg] at w
  -- cut it; complementary fee determines the new debt window
  obtain ⟨t',l,h⟩ := exists_between lt
  obtain ⟨k,g,hg,d,e,n,small⟩ := p.nick w (sub_pos.mpr l)
  have far := p.jamb_above ha (below hg)
  refine ⟨Z',c',lt',s',k,_,p.comp hg hf,a+d,t',
    (ptMap g.sp ⁻¹' A) ∩ (B.side k e)ᶜ,p.jamb_add far n.blade,h,fun x => ?_,?_,?_,?_⟩
  · exact (add_le_add (lo x) (small x)).trans (by rw [add_sub_cancel])
  · rw [pre_comp]
    rintro x ⟨hx,out⟩
    exact by_contradiction fun bad => disjoint_left.mp n.miss
      ((n.union_side p x).resolve_right out) ⟨bad,hx⟩
  · have w' := debt.pull g.map
    rw [map_neg,p.toll_pull hg ha.has] at w'
    rw [p.toll_add far.has n.blade.has,neg_add]
    exact w'.add (n.gain p)
  · rw [lines_comp,p.toll_add far.has n.blade.has,← sub_sub,
      ← p.toll_pull hg ha.has,← map_sub,compl_inter,compl_compl]
    exact n.glow p (lit.pull g.map)

lemma shine (r : (B.M i).special.gd.Tile L) (pos : 0 < ε) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ a, B.Jamb j a ∧ (∀ s, a s ≤ ε) ∧
      GlowAll (EPicR.pull f.map L - B.toll j a) := by
  have := (p.day i).chart.noetherian
  obtain ⟨U,res,max⟩ := wellFounded_gt.has_min
    {U : Opens (B.M i).special.space.Pt | Residual L ε (U : Set (B.M i).special.space.Pt)ᶜ}
    ⟨⊥,by simpa using p.start L pos⟩
  have empty : (U : Set (B.M i).special.space.Pt)ᶜ = ∅ := by
    by_contra e
    obtain ⟨Z,c,g,res'⟩ := p.smaller r res U.isOpen.isClosed_compl (nonempty_iff_ne_empty.mpr e)
    exact max ⟨_,c.isOpen_compl⟩ (show Residual L ε Zᶜᶜ by simpa)
      (show (U : Set (B.M i).special.space.Pt) ⊂ Zᶜ from
        ⟨fun _ hx hz => g.1 hz hx,fun d => g.2
          (fun _ hx => by_contradiction fun hz => hx (d hz))⟩)
  obtain ⟨_,j,f,hf,a,t,A,ha,lt,lo,sub,debt,lit⟩ := res
  rw [empty,preimage_empty,subset_empty_iff] at sub
  rw [sub,compl_empty] at lit
  exact ⟨_,_,hf,_,ha,fun s => (lo s).trans lt.le,
    ((pull_rational r.rational f.map).add debt.rational),lit⟩


lemma eventually_shine (rat : RealCoeff.Rational L)
    (plus : L ∈ (B.M i).special.gd.positive) (pos : 0 < ε) :
    ∀ᶠ j in B.skyfilter, ∀ f ∈ B.moves i j, ∃ a, B.Jamb j a ∧ (∀ s, a s ≤ ε) ∧
      GlowAll (EPicR.pull f.map L - B.toll j a) := by
  obtain ⟨j,f,hf,a,ha,lo,w⟩ := p.shine
    ((p.day i).tiled.tile (p.tiling_base _) rat plus) pos
  refine (B.eventually_below j).mono fun k jk g hg =>
    ⟨_,p.jamb_above ha jk,lo,?_⟩
  obtain ⟨h,hh⟩ := jk
  rw [p.uniq hg (p.comp hh hf),lines_comp,← p.toll_pull hh ha.has, ← map_sub]
  exact w.pull h.map

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
