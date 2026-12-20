module

public import OAI.NumberTheory.RankCircuits.Virtual.Dominated
public import OAI.NumberTheory.RankCircuits.Virtual.Project

/-!
# Spectral support: additive decomposition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

/-- Support in U. Demand simultaneous steep taps for any fences covering U. -/
def BandAt (W : World S v α) (x : ℝ) (F : Frame S) (U : Set F.M) (a : W.A x) :=
  ∀ s : Gates F, U ⊆ region s →
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s

def band (W : World S v α) (x : ℝ) (F : Frame S) (U : Set F.M) : Submodule L (W.A x) where
  carrier := {a | W.BandAt x F U a}
  zero_mem' := fun _ _ => ⟨0,W.eval_zero x,W.val_zero x,W.keeps_zero _ _⟩
  add_mem' := by
    intro a b ha hb s h
    obtain ⟨z,hz,rfl,gz⟩ := ha s h
    obtain ⟨w,hw,rfl,gw⟩ := hb s h
    exact ⟨z+w,hz.add hw,hz.val_add hw,gz.add gw⟩
  smul_mem' := by
    intro r a ha s h
    obtain ⟨z,hz,rfl,g⟩ := ha s h
    exact ⟨_,hz.smul r,hz.val_smul r,g.smul r⟩

lemma wrong_zero (p : Path U s) (sub : U ⊆ f.side) (hz : W.Eval x z)
    (h : W.Guard z (insert f.flip s)) : W.val x z = 0 := by
  apply h.zero hz
  · rcases p.dichotomy with h0|ha
    · exact ⟨_,Finset.mem_insert_self ..,neg_neg_of_pos (f.zero_mem.mp (sub h0))⟩
    · exact ha.insert _
  · rw [region_insert,p.eq]
    exact ((fence_disjoint f).mono_left sub).inter_eq

/-- One path's steep taps (even with different center as anchor)
suffice for support. -/
lemma Keeps.band (h : W.Keeps z y s) (p : Path U s) (hz : W.Eval x z) :
    W.val x z ∈ W.band x F U := by
  intro t ht
  suffices ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w y s ∧ W.Keeps w x t from
    let ⟨w,hw,e,_,g⟩ := this
    ⟨w,hw,e,g⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨z,hz,rfl,h,W.keeps_empty z _⟩
  | @insert f t _ ih =>
    rw [region_insert,subset_inter_iff] at ht
    obtain ⟨w,⟨a,ha⟩,e,h₁,h₂⟩ := ih ht.1
    obtain ⟨T,g₁,c₁⟩ := h₁.capture
    obtain ⟨V,g₂,c₂⟩ := h₂.capture
    have hc := Finset.mem_insert_self (axis F x a) (T∪V)
    obtain ⟨l,r,b⟩ := split ((tapped_union.mpr ⟨g₁,g₂⟩).with_axis ha) hc f

    obtain ⟨lr,ll⟩ := tapped_union.mp (tapped_insert.mp b.left).2
    have rr := (tapped_union.mp (tapped_insert.mp b.right).2).1
    have zero := wrong_zero p ht.2 (b.right.on_axis hc).eval ((c₁ rr).guard.insert b.right_steep)
    exact ⟨l,(b.left.on_axis hc).eval,
      by rw [← e, ← b.add hc, zero, add_zero], c₁ lr,(c₂ ll).insert b.left_steep⟩

lemma band_rep {a : W.A x} (ha : a ∈ W.band x F U) (p : Path U s) :
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s :=
  ha _ (by rw [p.eq])

lemma band_all (a : W.A x) : a ∈ W.band x F univ :=
  let ⟨z,hz,he⟩ := W.exists_eval x a
  he ▸ (W.keeps_empty z x).band .start hz

lemma band_empty {a : W.A x} (ha : a ∈ W.band x F ∅) : a = 0 := by
  obtain ⟨s,p⟩ := path (IsCell.empty (E := F.M))
  obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
  exact g.guard.zero hz (p.dichotomy.resolve_left (by simp)) p.eq

lemma band_split (h : IsCut U f.u f.b) {a : W.A x} (ha : a ∈ W.band x F U) :
    ∃ b ∈ W.band x F (U ∩ f.side), ∃ c ∈ W.band x F (U ∩ f.flip.side), b+c = a := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨z,⟨b,hb⟩,rfl,g⟩ := band_rep ha p
  obtain ⟨T,tap,cap⟩ := g.capture
  have hc := Finset.mem_insert_self (axis F x b) T
  obtain ⟨l,r,b⟩ := split (tap.with_axis hb) hc f
  exact ⟨_,
    ((cap (tapped_insert.mp b.left).2).insert b.left_steep).band (p.cut f h)
      (b.left.on_axis hc).eval, _,
    ((cap (tapped_insert.mp b.right).2).insert b.right_steep).band (p.cut _ h.flip)
      (b.right.on_axis hc).eval,
    b.add hc⟩

/-- Pre-warm representative with an extra contact. -/
lemma Keeps.prepare (h : W.Keeps z x s) (hz : W.Eval x z) (f : Fence F) :
    ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w x s ∧ W.Contact w x f := by
  obtain ⟨T,tap,cap⟩ := h.capture
  obtain ⟨a,ha⟩ := hz
  have hc := Finset.mem_insert_self (axis F x a) T
  obtain ⟨b,w,h⟩ := substitute (tap.with_axis ha) hc f
  obtain ⟨h₁,h₂⟩ := tapped_insert.mp h.tapped
  exact ⟨w,(h₂.on_axis hc).eval,h.val hc,cap (tapped_insert.mp h₂).2,b,h₁⟩

/-- **Directness.** Pre-warm a representative on one side. Then
the difference splits *exactly*, preserving arbitrarily high valuation. -/
lemma band_disjoint (h : IsCut U f.u f.b) (hf : 0 ≤ f.b) {a : W.A x}
    (hl : a ∈ W.band x F (U ∩ f.side)) (hr : a ∈ W.band x F (U ∩ f.flip.side)) :
    a = 0 := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨l,el,rfl,gl⟩ := band_rep hl (p.cut _ h)
  obtain ⟨w,ew,eq,gw⟩ := band_rep hr (p.cut _ h.flip)
  obtain ⟨r,er,eq',gr,warm⟩ := gw.prepare ew f
  obtain ⟨sl,kl⟩ := keeps_insert.mp gl
  obtain ⟨sr,kr⟩ := keeps_insert.mp gr
  have high := (el.sub er).zero_iff.mp (by rw [el.val_sub er,eq',eq,sub_self])
  obtain ⟨b,hb⟩ := sl.contact.sub warm
  obtain ⟨T,tap,cap⟩ := (kl.sub kr).capture
  apply norm_le_zero_iff.mp
  refine exp_test le_rfl fun a _ => ?_
  have hc := Finset.mem_insert_self (axis F x a) (insert (spare f x b) T)
  obtain ⟨l',r',branch,e⟩ := split_exact ((tap.insert hb).with_axis (high a)) hc hf
    (.inl ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
  -- l-l' = r+r', simultaneously steep tapped on both sides

  have ee : l-l' = r+r' := by rw [sub_eq_iff_eq_add, ← sub_add_cancel l r, e]; abel
  have kl' := (cap (tapped_insert.mp (tapped_insert.mp branch.left).2).2).insert branch.left_steep
  have steep : W.Steep (l-l') x f.flip := by rw [ee]; exact sr.add branch.right_steep
  have ht := branch.left.on_axis hc
  have zero := wrong_zero (p.cut f h) inter_subset_right (el.sub ht.eval)
    ((gl.sub kl').guard.insert steep)
  rw [el.val_sub ht.eval,sub_eq_zero] at zero
  exact zero.symm ▸ ht.norm_le

lemma grains (W : World S v α) (x) (F : Frame S) : Grains (W.band x F) where
  all := band_all
  hit_empty := band_empty
  mono := fun _ _ le _ ha s hs => ha s (le.trans hs)
  split {U u b} h := fun {_} => band_split (f := ⟨u,b,h.dir⟩) h
  disj {U u b} h a hl hr := by
    let f : Fence F := ⟨u,b,h.dir⟩
    rcases le_total 0 f.b with hb|hb
    · exact band_disjoint (f := f) h hb hl hr
    · exact band_disjoint (f := f.flip) h.flip (neg_nonneg.mpr hb) hr
        (by rw [Fence.flip_flip]; exact hl)

/-- Projection in the evaluation algebra. -/
def e (W : World S v α) (x) (F : Frame S) (U) := (W.grains x F).e U

end World
end OAI.NumberTheory.RankCircuits.Virtual
