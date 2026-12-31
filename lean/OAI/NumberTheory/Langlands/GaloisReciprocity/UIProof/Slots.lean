module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Radial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-!
# Slot UI from one tape to another

We only need a unit-multiplier anchor with some good width at each
short (nonmaximal length) box. By radial comparison this controls
width zero. Switch gives exact tilt comparison at width zero with
any other unit-multiplier tape. Longer boxes are sandwiched (at broad
width) between their halves and the neutral tape.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac Classical

variable {L : ℝ}

private lemma halves (x : FBand L) : ∃ l r : FBand L, l.len < L ∧ r.len < L ∧
    FBand.Partition {l,r} x.lo x.hi := by
  have := x.short
  have := x.lt
  let l : FBand L := ⟨x.lo, (x.lo+x.hi)/2, by linarith, by linarith⟩
  let r : FBand L := ⟨(x.lo+x.hi)/2, x.hi, by linarith, by linarith⟩
  refine ⟨l,r, by unfold FBand.len; dsimp [l]; linarith,
    by unfold FBand.len; dsimp [r]; linarith, ?_⟩
  simpa using (FBand.Partition.singleton l).union (FBand.Partition.singleton r)

private lemma epi_of_spans {R : Arith} {X Y Z : R.Bundle}
    {f : Mor X.obj Z.obj} {g : Mor Y.obj Z.obj}
    (h : (X.map Z f).range ⊔ (Y.map Z g).range = ⊤) :
    (R.η.map (bip.desc f g)).Epic := by
  let k := R.η.map (bip.desc f g) ≫ₐ Z.iso.hom
  have e : k.Epic := by
    rw [Mor.epic_iff_range]
    apply top_unique
    rw [← h]
    refine sup_le ?_ ?_
    · have eq : X.map Z f = (X.iso.inv ≫ₐ R.η.map bip.inl) ≫ₐ k := by
        rw [Mor.seq_assoc]
        unfold k
        rw [← Mor.seq_assoc (R.η.map bip.inl), ← AF.map_seq, bip.inl_desc]
        rfl
      exact eq.symm ▸ Mor.range_seq_le _ _
    · have eq : Y.map Z g = (Y.iso.inv ≫ₐ R.η.map bip.inr) ≫ₐ k := by
        rw [Mor.seq_assoc]
        unfold k
        rw [← Mor.seq_assoc (R.η.map bip.inr), ← AF.map_seq, bip.inr_desc]
        rfl
      exact eq.symm ▸ Mor.range_seq_le _ _
  simpa [k] using e.seq Z.iso.inv_epic

private lemma spanning [ETape.StructureAPI]
    {R : Arith} {P : PrimePlaces R} {A : ETape P L}
    (hA : A.Valid) (X : Box L) {l r : FBand L} (p : FBand.Partition {l,r} X.band.lo X.band.hi) (w) :
    (R.η.map (bip.desc (A.res X (X.withBand l) w) (A.res X (X.withBand r) w))).Epic :=
  epi_of_spans (X := A.S (X.withBand l) w) (Y := A.S (X.withBand r) w)
    (Z := A.S X w) (by simpa using (hA.structured.resG_subdivide w p).1)

lemma slots [DeviationAPI] [ETape.DepthAPI] [ETape.StructureAPI] [Slot.SystemAPI]
    {I : Type} {U : UFrame I} {b : I → Base} [∀ i, (b i).Valid]
    {A B : ∀ i, ETape (b i).P L}
    (hA : ∀ i, (A i).Valid) (ha : ∀ i, (A i).mult = 1)
    (hB : ∀ i, (B i).Valid) (hb : ∀ i, (B i).mult = 1)
    (h : ∀ Y : Box L, Y.band.len < L → ∃ u, UI U (fun i => (B i).S Y u))
    (X : Box L) (w : ℝ) :
    UI U (fun i => (A i).S X w) := by
  obtain ⟨v,hv⟩ := exists_gt X.mass
  apply (ui_width hA X w v).mpr
  have short (Y : Box L) (hy : Y.band.len < L) : UI U (fun i => (A i).S Y v) := by
    obtain ⟨u,hu⟩ := h Y hy
    apply (ui_width hA Y v 0).mpr
    refine ui_of_tilt ?_ ?_ ((ui_width hB Y 0 u).mpr hu)
    · intro i
      rw [(hA i).rankS, (hB i).rankS, ha, hb]
    · exact fun i => slot_tilt (hA i) (hB i) (ha i) (hb i) hy
  have tape : UI U (fun i => (A i).T v) := by
    have h0 := X.mass_pos.le.trans hv.le
    exact UI.of_neutral ⟨v, .of_forall fun i => by rw [(hA i).rank h0, ha, one_mul]⟩
      (.of_forall fun i => (hA i).neutral h0)
  obtain ⟨l,r,hl,hr,p⟩ := halves X.band
  exact ((short (X.withBand l) hl).bip (short (X.withBand r) hr)).sandwich tape
    (.of_forall fun i => ⟨_,_,spanning (hA i) X p v,((hA i).ev_sat hv).monic⟩)

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
