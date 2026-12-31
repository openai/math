module

public import OAI.NumberTheory.Langlands.PortArray
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Jointly visible tensor ports -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

variable {A : Ac} [Tensor A] {W W' V X X' Y Y' : A}

def Through (p : Port X W) (q : Port Y W) : Prop :=
  ∃ a : Port X Y, a.trans q = p

def Apart (p : Port X W) (q : Port Y W) : Prop :=
  ∃ r : Port (X ⊗ₒ Y) W, (inl ..).trans r = p ∧ (inr ..).trans r = q

variable {p : Port X W} {q : Port Y W}

theorem Through.refl (p : Port X W) : Through p p :=
  ⟨_, refl_trans p⟩

theorem Through.trans {r : Port V W} (h : Through p q) (g : Through q r) :
    Through p r := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨_, trans_assoc ..⟩

theorem Through.post (h : Through p q) (c : Port W W') :
    Through (p.trans c) (q.trans c) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,(trans_assoc ..).symm⟩

theorem Through.tensor {p' : Port X' W'} {q' : Port Y' W'}
    (h : Through p q) (g : Through p' q') :
    Through (p.tensor p') (q.tensor q') := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨_, tensor_trans_tensor ..⟩

namespace Apart

theorem post (h : Apart p q) (r : Port W W') :
    Apart (p.trans r) (q.trans r) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a.trans r, (trans_assoc ..).symm, (trans_assoc ..).symm⟩

theorem through (h : Apart p q) {p' : Port X' W} {q' : Port Y' W}
    (a : Through p' p) (b : Through q' q) :
    Apart p' q' := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  refine ⟨(a.tensor b).trans r, ?_, ?_⟩
  · rw [← trans_assoc, inl_trans_tensor, trans_assoc]
  · rw [← trans_assoc, inr_trans_tensor, trans_assoc]

theorem right (h : Apart p q) {q' : Port Y' W} (b : Through q' q) :
    Apart p q' := h.through (.refl p) b

theorem both (X Y : A) : Apart (inl X Y) (inr X Y) :=
  ⟨_, trans_refl _, trans_refl _⟩

theorem symm (h : Apart p q) : Apart q p := by
  obtain ⟨a,rfl,rfl⟩ := h
  apply post
  refine ⟨ofIso (tBraid ..), ?_, ?_⟩
  · exact inl_ofIso ..
  · rw [inr, trans_mk_ofIso]
    exact congrArg (mk _) (by strings)

theorem tensor {p' : Port X' W'} {q' : Port Y' W'}
    (h : Apart p q) (g : Apart p' q') :
    Apart (p.tensor p') (q.tensor q') := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  rw [← tensor_trans_tensor, ← tensor_trans_tensor]
  apply post
  refine ⟨ofIso (tInterchange ..), ?_, ?_⟩
  · simp only [inl, trans_mk_ofIso, tensor_mk]
    exact congrArg (mk _) (by unfold tInterchange; strings)
  · simp only [inr, trans_mk_ofIso, tensor_mk]
    exact congrArg (mk _) (by unfold tInterchange; strings)

theorem array (h : Apart p q) (I : Type*) [Finite I] :
    Apart (p.trans (rep I W)) (q.array I) := by
  unfold rep Port.array
  rw [← trans_assoc p, ← trans_assoc (ofIso _)]
  apply post
  suffices Apart (p.trans (inr (copies.Reg A I) W))
      ((refl (copies.Reg A I)).tensor q) from this.right ⟨_,rfl⟩
  obtain ⟨a,rfl,rfl⟩ := h
  rw [← trans_refl (refl _), ← tensor_trans_tensor, trans_assoc, ← inr_trans_tensor (refl _),
    ← trans_assoc]
  apply post
  let R := copies.Reg A I
  refine ⟨ofIso ((tAssoc ..).symm.trans (((tBraid X R).tensor (.refl Y)).trans
    (tAssoc ..))), ?_, ?_⟩
  · rw [inl_ofIso, inl, inr, trans_mk]
    exact mk_eq_mk.mpr ⟨tBraid R Y, by strings⟩
  · rw [inr, trans_mk_ofIso, inr, refl, ofIso, tensor_mk]
    exact mk_eq_mk.mpr ⟨(tLUnit _).symm, by unfold tInterchange; strings⟩

theorem comm (h : Apart p q) (f : Mor X X) (g : Mor Y Y) :
    p.insert f ≫ₐ q.insert g = q.insert g ≫ₐ p.insert f := by
  obtain ⟨a,rfl,rfl⟩ := h
  simp [insert_trans, ← insert_seq, wl_seq_wr, wr_seq_wl]

end Apart
end OAI.NumberTheory.Langlands.Port
