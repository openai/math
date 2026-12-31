module

public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Port action on endomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

variable {A : Ac.{0}} [Tensor A] {X Y Z : A}

@[no_expose] def send (p : Port X Y) (a : Mor X X) : Mor Y Y :=
  p.lift (fun P f => f.inv ≫ₐ a ▷ₐ P ≫ₐ f.hom) (by
    intro P f Q g e h
    apply f.hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq,← h,Mor.seq_assoc,IsoA.hom_inv_seq,← Mor.seq_assoc,← Mor.seq_assoc,
      wl_seq_wr,wr_seq_wl])

theorem send_mk (P : A) (f : IsoA (X ⊗ₒ P) Y) (a) :
    send (.mk P f) a = f.inv ≫ₐ a ▷ₐ P ≫ₐ f.hom := by rw [send,Port.lift_mk]

theorem send_eq (P : A) (f : IsoA (X ⊗ₒ P) Y) (a b) :
    send (.mk P f) a = b ↔ a ▷ₐ P ≫ₐ f.hom = f.hom ≫ₐ b := by
  rw [← f.hom_isIso.cancel_left,send_mk,IsoA.hom_inv_seq]

theorem eq_send (P : A) (f : IsoA (X ⊗ₒ P) Y) (a) :
    a ▷ₐ P ≫ₐ f.hom = f.hom ≫ₐ send (.mk P f) a :=
  (send_eq ..).mp rfl

@[simp] theorem send_inl (Y : A) (a : Mor X X) :
    send (.inl X Y) a = a ▷ₐ Y := by simp [Port.inl,send_mk]

@[simp] theorem send_inr (X : A) (a : Mor Y Y) :
    send (.inr X Y) a = X ◁ₐ a := (send_eq ..).mpr (tBraid_nat ..)

theorem send_ofIso_eq (e : IsoA X Y) (a b) :
    send (.ofIso e) a = b ↔ a ≫ₐ e.hom = e.hom ≫ₐ b := by
  rw [Port.ofIso,send_eq,IsoA.trans_hom,← Mor.seq_assoc,tRUnit_nat,Mor.seq_assoc,
    Mor.seq_assoc,(tRUnit X).hom_isIso.cancel_left]

@[simp] theorem send_refl (a : Mor X X) : send (.refl X) a = a :=
  (send_ofIso_eq ..).mpr (by simp)

@[simp] theorem send_aid (p : Port X Y) : send p (aid X) = aid Y := by
  cases p; simp [send_mk]

theorem send_add (p : Port X Y) (a b) : send p (a+b) = send p a + send p b := by
  cases p; simp [send_mk,add_tMap,Mor.add_seq,Mor.seq_add]

theorem send_seq (p : Port X Y) (a b) : send p (a ≫ₐ b) = send p a ≫ₐ send p b := by
  cases p; simp [send_mk,wr_seq]

theorem send_trans (p : Port X Y) (q : Port Y Z) (a) :
    send (p.trans q) a = send q (send p a) := by
  cases p; cases q; rename_i P f Q g
  rw [Port.trans_mk, send_eq]
  simp only [IsoA.trans_hom,IsoA.symm_hom,IsoA.tensor_hom,IsoA.refl_hom,Mor.seq_assoc]
  rw [← Mor.seq_assoc,← tMap_aid,tAssoc_inv_nat,Mor.seq_assoc,← Mor.seq_assoc _ _ g.hom,
   ← wr_seq,eq_send,wr_seq,Mor.seq_assoc,eq_send _ g]

theorem send_emb {α : Type} (L : α → A) {s t : Ctx α} (e : s.Emb t)
    (a : ∀ i, Mor (L (s.lab i)) (L (s.lab i)))
    (b : ∀ j, Mor (L (t.lab j)) (L (t.lab j)))
    (h : ∀ i, HEq (b (e i)) (a i))
    (h' : ∀ j ∉ Set.range e, b j = aid _) :
    send (e.port L) (s.shape.map a) = t.shape.map b := by
  let d := e.split
  let v := s.pair d.rest
  let c : ∀ i, Mor (L (v.lab i)) (L (v.lab i))
    | .inl i => a i
    | .inr _ => aid _
  rw [Ctx.Emb.port_split L d,send_eq,← d.rest.shape.map_aid]
  refine d.iso.coh_nat_pos (L := L) (M := L) c b ?_
  rintro (i|j)
  · rw [d.spec]; exact h _
  · rw [h']
    · rw [d.iso.lab]
    · rintro ⟨i,hi⟩
      rw [← d.spec] at hi
      cases d.iso.equiv.injective hi

end OAI.Probability.Langlands.Amal
