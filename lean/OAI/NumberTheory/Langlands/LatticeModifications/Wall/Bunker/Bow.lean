module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.StillLine

/-!
# Pointing at subsets: fee movements modelled on the stage
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

/-- Weak curvature after fee a, vanishing on the gate g. -/
structure Bow (B : Bunker S) (i : B.I) (L : B.Line i) (a g : B.Site → ℝ) : Prop where
  has : B.Has i a
  jamb : B.Jamb i g
  weak : L - B.toll i a ∈ (B.M i).special.gd.weak
  still : Still (L - B.toll i a) (B.side i g)

namespace Policy
variable (p : B.Policy) {L M : B.Line i} {a b g : B.Site → ℝ}
include p

lemma bow_zero (hg : B.Jamb i g) : B.Bow i 0 0 g := by
  have e : 0 - B.toll i 0 = 0 := sub_eq_zero.mpr (p.toll_const i 0).symm
  exact ⟨p.has_const i 0,hg, by rw [e]; exact zero_mem _, by rw [e]; exact .zero _ _⟩

lemma bow_add (ha : B.Bow i L a g) (hb : B.Bow i M b g) :
    B.Bow i (L+M) (a+b) g := by
  have e : L+M - B.toll i (a+b) = L - B.toll i a + (M - B.toll i b) := by
    rw [p.toll_add ha.has hb.has,add_sub_add_comm]
  exact ⟨ha.has.add hb.has,ha.jamb,e.symm ▸ add_mem ha.weak hb.weak,
    e.symm ▸ ha.still.add hb.still⟩

lemma bow_smul (ha : B.Bow i L a g) {r : ℝ} (hr : 0 ≤ r) :
    B.Bow i (r • L) (r • a) g := by
  have e : r • L - B.toll i (r • a) = r • (L - B.toll i a) := by
    rw [p.toll_smul ha.has,smul_sub]
  exact ⟨ha.has.smul r,ha.jamb,e.symm ▸ PointedCone.smul_mem _ hr ha.weak,
    e.symm ▸ ha.still.smul r⟩

lemma bow_sum {α : Type*} {P : α → B.Line i} {c : α → B.Site → ℝ} (I : Finset α)
    (hg : B.Jamb i g) (h : ∀ k, B.Bow i (P k) (c k) g) :
    B.Bow i (∑ k ∈ I, P k) (∑ k ∈ I, c k) g := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using p.bow_zero hg
  | @insert k I ne ih =>
    simpa only [Finset.sum_insert ne] using p.bow_add (h k) ih

lemma bow_move (ha : B.Bow i L a g) (hf : f ∈ B.moves i j) :
    B.Bow j (EPicR.pull f.map L) a g where
  has := ha.has.above (below hf)
  jamb := p.jamb_above ha.jamb (below hf)
  weak := by
    rw [← p.toll_pull hf ha.has, ← map_sub]
    exact GD.weak_pull f.map ha.weak
  still := by
    rw [← p.toll_pull hf ha.has, ← map_sub,p.side_move ha.jamb hf]
    exact ha.still.pull f.map

lemma bow_clip (ja : B.Jamb i a) (ha : B.Bow i L a g)
    (hb : B.Has i b) (w : L - B.toll i b ∈ (B.M i).special.gd.weak)
    (hm : B.Jamb i (a ⊓ b))
    {g'} (hg : B.Jamb i g') (sub : ∀ s, 0 < g' s → 0 < g s ∧ a s ≤ b s) :
    B.Bow i L (a ⊓ b) g' where
  has := hm.has
  jamb := hg
  weak := p.inf_weak ha.has hb hm.has ha.weak w
  still := by
    have d := p.jamb_sub ja hm inf_le_left
    have t := p.still_toll hg d (fun s h => by
      rw [Pi.sub_apply,Pi.inf_apply,inf_eq_left.mpr (sub s h).2,sub_self]
      exact lt_irrefl _)
    have v := ha.still.mono (p.side_sub hg ha.jamb (fun s h => (sub s h).1))
    rw [p.toll_sub ja.has hm.has] at t
    simpa only [sub_add_sub_cancel] using v.add t

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
