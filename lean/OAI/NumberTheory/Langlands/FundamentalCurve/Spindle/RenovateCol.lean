module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColLeg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Renovate
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Column renovations induce recuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}


attribute [local instance_reducible] Sheet.col

lemma leg_iso {D : Ac} {A B : D} (c : Col) (x : IsoA A B) (i) :
    (c.pack A).inc i ≫ₐ (c.iso x).hom = x.hom ≫ₐ (c.pack B).inc i :=
  Pack.inc_map ..

namespace Renovate
variable {X Y : C} {s : Sheet S X} {t : Sheet S Y}
variable {x : IsoA X Y} {e : s.w.Iso t.w}

lemma move_leg (c : Col) (f : IsoA s.E t.E) (i) :
    (S.table s.w).map ((c.pack s.E).inc i) ≫ₐ (pairMove S e (c.iso f)).hom =
      (pairMove S e f).hom ≫ₐ (S.table t.w).map ((c.pack t.E).inc i) := by
  change (_ ◁ₐ S.amp.map ((c.pack s.E).inc i)) ≫ₐ
      (e.coh S.slot).hom ⊗ₐ S.amp.map (c.iso f).hom =
    ((e.coh S.slot).hom ⊗ₐ S.amp.map f.hom) ≫ₐ _ ◁ₐ S.amp.map ((c.pack t.E).inc i)
  rw [tMap_seq_tMap,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,
    ← AF.map_seq,leg_iso,AF.map_seq]

set_option backward.isDefEq.respectTransparency.types false in
lemma col (h : Renovate s t x e) (c : Col) : Renovate (s.col c) (t.col c) (c.iso x) e := by
  obtain ⟨f,p⟩ := h
  refine ⟨c.iso f, (c.pack X).ext_out ?_⟩
  intro i
  change _ ≫ₐ seat s c ≫ₐ (pairMove S e (c.iso f)).hom = _ ≫ₐ _ ≫ₐ seat t c
  rw [← Mor.seq_assoc _ (c.iso x).hom, leg_iso,← Mor.seq_assoc,seat_leg,
    Mor.seq_assoc,Mor.seq_assoc,seat_leg,move_leg (e := e),← Mor.seq_assoc]
  exact (Mor.seq_assoc s.inc (pairMove S e f).hom
    ((S.table t.w).map ((c.pack t.E).inc i))).symm.trans (congrArg (· ≫ₐ _) p)

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma fees (h : Renovate s t x e) {K : Sb X} (k : s.reg K) :
    t.reg (x.sub K) ∧ t.g (x.sub K) = (s.g K).submatrix e.equiv.symm e.equiv.symm := by
  obtain ⟨f,p⟩ := h
  have m : (pairMove S e f).hom = (S.reindex e s.E).hom ≫ₐ S.move _ f.hom := by
    rw [Stage.reindex,IsoA.tensor_hom,IsoA.refl_hom,Stage.move,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]
    rfl
  have q := Booth.laws.regular_reindex e k
  change t.reg (x.hom.push K) ∧ t.g (x.hom.push K) = _
  rw [Sheet.reg,Sheet.g,← Mor.seq_push,← p,m,Mor.seq_push,Mor.seq_push]
  refine ⟨Booth.laws.regular_push _ q,?_⟩
  rw [Recut.splitFee f.hom f.inv f.hom_inv q,Booth.laws.g_reindex e k]
  rfl

lemma recut (h : Renovate s t x e) : Recut s t x e.equiv.symm where
  reg K := by
    refine ⟨fun k => ?_, fun k => (h.fees k).1⟩
    have i : s.reg (x.inv.push (x.hom.push K)) := (h.symm.fees k).1
    simpa [← Mor.seq_push] using i
  g k := (h.fees k).2

end Renovate
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
