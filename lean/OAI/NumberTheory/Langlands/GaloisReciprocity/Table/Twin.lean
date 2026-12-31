module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Spin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Hub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Shear

/-!
# Shears on matched diagrams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {R : Type} [CommRing R]

def Quest.one (Q : Quest t R) (p : t.good) := Q.c p 1

namespace Tune

variable [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q) (m : a.scene.Matches) (v : Q.Row)

lemma high_turn :
    Pair.Turns (a.hall.atLow m a.audience) (a.hall.hub m Q.one) v (a.hall.pair m).hi
      (a.K v) := by
  let c (i) := (m.q i).high
  let d (i) := (m.q i).low.comp (a.d i).sf
  have dl (x) : a.tgt d x = m.low (a.scene.sf x) := by
    obtain ⟨_,rfl⟩ := a.zoom.exists_rep x; rfl
  have h : a.tgt d a.hall.strong = a.ctrl c a.hall.full := by
    rw [dl,a.hall.lift_strong]
    exact m.iso a.hall.horiz
  refine ⟨underCut (a.across v c) (a.across_full v c),
    fun x => Subtype.ext (a.across_ctrl v c x.val), fun w u => ?_⟩
  apply Subtype.ext
  change a.across v c (( _ ⊓ (a.hall.hub m Q.one).atom u).val) = _
  rw [Apex.hub_atom_meet,Apex.hub_atom_meet]
  change a.across v c (m.low (a.scene.sf _) ⊓ _) = m.low (a.scene.sf _) ⊓ _
  rw [← dl,← dl]
  exact a.across_tgt v c d h _ w u (Filter.Eventually.of_forall fun i =>
    (a.tight i v).carry u w (highBout (m.q i) (Q.one ⁻¹' {u})
      (fun p e => (Q.even _ p.property 1).trans e)))

lemma low_turn :
    Pair.Turns (a.hall.atHigh m a.audience) (a.hall.hub m Q.one) v (a.hall.pair m).lo
      (a.K v) := by
  let c (i) := (m.q i).low
  let d (i) := (m.q i).high.comp (a.d i).sf
  have dl (x) : a.tgt d x = m.high (a.scene.sf x) := by
    obtain ⟨_,rfl⟩ := a.zoom.exists_rep x; rfl
  have h : a.tgt d a.hall.strong = a.ctrl c a.hall.full := by
    rw [dl,a.hall.lift_strong]
    exact (m.iso a.hall.horiz).symm
  have f : a.across v c (a.hall.arena m) = a.hall.arena m := by
    rw [Apex.arena,← m.iso a.hall.horiz]; exact a.across_full v c
  refine ⟨underCut (a.across v c) f,
    fun x => Subtype.ext (a.across_ctrl v c x.val), fun w u => ?_⟩
  apply Subtype.ext
  change a.across v c (( _ ⊓ (a.hall.hub m Q.one).atom u).val) = _
  rw [Apex.hub_atom_meet,Apex.hub_atom_meet]
  change a.across v c (m.high (a.scene.sf _) ⊓ _) = m.high (a.scene.sf _) ⊓ _
  rw [← dl,← dl]
  exact a.across_tgt v c d h _ w u (Filter.Eventually.of_forall fun i =>
    (a.tight i v).carry u w (lowBout (m.q i) (Q.one ⁻¹' {u}) (fun _ e => e)))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
