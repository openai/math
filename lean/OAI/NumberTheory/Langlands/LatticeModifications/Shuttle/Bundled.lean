module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Gap
public import OAI.NumberTheory.Langlands.DG.SeqChange

/-!
# Bundled scripts of a box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG DG.seq
variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {A : Face} {D : DGCat.{0}} [Stable D]
variable (B : Crate A) (sub : A ⊆ H.st.F)
  (P : Price D.triCat) (j : Enh (cpx (Raw H v)) D)

@[instance_reducible]
def onFull {C T : DGCat.{0}} (S : C.Obj → Prop) (Q : T.Obj → Prop)
    (F : Strict C T) (h : ∀ X : (C.full S).Obj, Q (F.obj X.1)) :
    Strict (C.full S) (T.full Q) where
  obj X := ⟨_,h X⟩
  map {X Y} := F.map (X := X.1) (Y := Y.1)
  map_id X := F.map_id X.1
  map_comp {X Y Z} := F.map_comp (X := X.1) (Y := Y.1) (T := Z.1)

lemma onFull_ι {C T : DGCat.{0}} (S : C.Obj → Prop) (Q : T.Obj → Prop)
    (F : Strict C T) (h) :
    ((T.ι Q).comp (onFull S Q F h)).enh = (F.comp (C.ι S)).enh :=
  rfl

namespace Crate

abbrev Bundle := Scripts (B.scripts P (B.restrict sub j))

@[instance_reducible] def slope : Strict (cpx (B.cells H v)) (cpx (Raw H v)) :=
  cpx.map (B.pour _ _ sub)

omit [Stable D] in
lemma slope_comp (X : Diag DG.seq (cpx (B.cells H v))) :
    (B.restrict sub j).comp X = j.comp (((B.slope sub).post DG.seq).obj X) := by
  rw [← Strict.enh_comp, ← DGCat.Obj.comp_assoc]
  rfl

lemma spill_ok (X : (B.Bundle sub P j).Obj) :
    P.Pres j (((B.slope sub).post DG.seq).obj X.1) := by
  unfold Price.Pres
  rw [← B.slope_comp sub j]
  exact X.2.2

@[instance_reducible]
def spill : Strict (B.Bundle sub P j) (Scripts (P.Pres j)) :=
  onFull _ _ ((B.slope sub).post DG.seq) (B.spill_ok sub P j)

lemma slope_qff : (B.slope (v := v) sub).QFF :=
  Yard.liftQFF _

lemma spill_qff : (B.spill sub P j).QFF :=
  fun X Y => (B.slope_qff sub).post DG.seq X.1 Y.1

lemma gapped_spill (X : (B.Bundle sub P j).Obj) :
    Gapped B ((B.spill sub P j).obj X).1 := by
  obtain ⟨w,hw,k⟩ := X.2.1
  exact ⟨w,hw,fun n => HighCells.lift (k n) _⟩

lemma spill_cone (c : ScriptCone (P.Pres j) j) :
    ∃ c' : ScriptCone (B.scripts P (B.restrict sub j)) (B.restrict sub j),
      c'.apex.h = (B.spill sub P j).h ⋙ c.apex.h := by
  obtain ⟨c',e⟩ := c.pull_source (B.slope sub).enh (B.spill sub P j).enh (by
    rw [Strict.enh_post, ← Strict.comp_enh, ← Strict.comp_enh]
    exact onFull_ι ..)
  exact ⟨c', (congrArg DGCat.Obj.h e).trans (by rw [DGCat.Obj.comp_h, Strict.enh_h])⟩

end Crate

lemma src_apex {R : DGCat.{0}} {k : Enh R D} {S : Diag DG.seq R → Prop}
    (dc : P.DirectComplete) (c : ScriptCone S k) (X : (Scripts S).Obj)
    (h : P.Pres k X.1) {Y} (e : c.apex.h.obj X ≅ Y) :
    ∃ f : k.comp X.1 ⟶ DG.seq.const Y, P.SRC f := by
  obtain ⟨i⟩ := (c.colim X).isConst.iso_const' e
  exact ⟨atV c.u X ≫ i.hom, (Price.StrongSeq.src_iff h dc).2
    ((c.colim X).square (.refl _) i (Category.id_comp _).symm)⟩

namespace Crate

def Bright (q : ℤ) (X : (B.Bundle sub P j).Obj) : Prop :=
  ∃ w, B.Core w ∧ ∀ n, Degrees q (X.1.ob n) ∧
    ∀ i, w ≤ ((X.1.ob n).cell i).grain.width

lemma supplies (dc : P.DirectComplete) (c : ScriptCone (P.Pres j) j)
    (q : ℤ) (X : (B.Bundle sub P j).Obj) (h : B.Bright sub P j q X)
    {Y} (e : c.apex.h.obj ((B.spill sub P j).obj X) ≅ Y) :
    B.Supplies P (B.restrict sub j) q Y := by
  obtain ⟨w,hw,g⟩ := h
  refine ⟨_,w,hw,g,?_⟩
  rw [B.slope_comp sub j]
  exact src_apex P dc c ((B.spill sub P j).obj X) ((B.spill sub P j).obj X).2 e

end Crate

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
