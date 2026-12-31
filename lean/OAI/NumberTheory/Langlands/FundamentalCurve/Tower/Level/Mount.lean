module

public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Mounting strict frames on a wire
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED
open scoped Ac

lemma merge_nat {C : Ac} [Tensor C] {U V S Z P : C} (n : Mor P (S ⊗ₒ Z)) (f : Mor U V) :
    f ⊗ₐ aid P ≫ₐ aid V ⊗ₐ n ≫ₐ (tAssoc _ _ _).inv =
      (aid U ⊗ₐ n ≫ₐ (tAssoc _ _ _).inv) ≫ₐ (f ⊗ₐ aid S) ⊗ₐ aid Z := by
  rw [Mor.seq_assoc _ _ ((f ⊗ₐ aid S) ⊗ₐ aid Z), ← tAssoc_inv_nat,tMap_aid,
    ← Mor.seq_assoc,← Mor.seq_assoc (aid U ⊗ₐ n),← tMap_seq,← tMap_seq]
  simp


section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

public theorem hScalar_eq [Algebra K0 B.k]
    (h : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a) (a : K0) :
    L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a := by
  change L.H.kEnd (L.H.kEnd.symm (((L.horiz false).F.seq L.H.objT).mapUnit
    (B.R.scalarsN (algebraMap K0 B.k a)))) = _
  have k : B.R.scalarsN (algebraMap K0 B.k a) = B.heightScalar a := h a
  erw [L.H.kEnd.apply_symm_apply,k,TFun.seq_mapUnit]
  change aid _ ≫ₐ L.hScalar a ≫ₐ aid _ = _
  rw [Mor.seq_aid,Mor.aid_seq]

end

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] (L : T.Level) [L.Stock]

/-- After a rank-one spectator on the right, a strict frame on a wire. The
coefficient action lives on the horizontal wire; one can compose with
`L.liftEnd` (see `WireEnd`). -/
public theorem exists_mount (hv : L.hScalar.Valid)
    (hs : L.hScalar.StrictFraming L.scalarHom)
    {d : Type} [Fintype d] {D} (hd : L.hScalar.Horizontal (d := d) D) :
    ∃ (P X : B.R.NG) (g : Gauge (D.post (tRight (L.wire P).inB)) (L.wire X))
      (C : CommAlgCat.{0} B.k) (p : Framed B.k d C)
      (σ : C →ₐ[B.k] L.H.End L.scalarHom (L.wire X).gen),
      (L.wire P).rank = 1 ∧ (L.wire X).rank = brank (D 0) ∧
      g.Strict ∧ g.Reads p (fun b => KEnd.hom (σ b)) ∧
      Function.Injective σ ∧
      ∀ b, (L.wire X).Strict (L.wire X) (KEnd.hom (σ b)) := by
  obtain ⟨U,hU⟩ := Stock.any_rank (L := L) _ hd.pos.le
  obtain ⟨S,hS,i,hi⟩ := Stock.fit_wire (L := L) (D 0) U hU.symm
  obtain ⟨Z,hZ,t,ht⟩ := Stock.diffuse_spect (L := L)
  let V := U ⊗ₒ S
  let X := V ⊗ₒ Z
  let m := L.wireMul V Z
  have hm : ((L.wire V).tensor (L.wire Z)).StrictIso (L.wire X) (L.H.gen.iso m) :=
    Arith.Bundle.strictIso_mapIso _ _ (L.H.obj.iso m)
  have sp : 0 < brank (L.wire S).inB := lt_of_lt_of_eq zero_lt_one hS.symm
  obtain ⟨g,C,σ,p,-,hg,hr,hi,hσ,-⟩ := hs (hd.spect hv sp) ht (X := L.wire X)
    ((hi.tensor (L.wire Z).strictIso_refl).trans hm)
  let P := S ⊗ₒ Z
  let A := D.post (tRight (L.wire P).inB)
  let n := L.wireMul S Z
  let j (W) : IsoA (A W) ((D W ⊗ₒ (L.wire S).inB) ⊗ₒ (L.wire Z).inB) :=
    ((IsoA.refl (D W)).tensor n.symm).trans (tAssoc ..).symm
  have mul (U V : B.R.NG) :
      (L.wire (U ⊗ₒ V)).rank = (L.wire U).rank * (L.wire V).rank :=
    (L.H.rank_iso (L.H.gen.iso (L.wireMul U V))).symm.trans (L.H.rank_tensor ..)
  refine ⟨P,X,g.change j,C,p,σ,?_,?_,hg.change j,?_,hi,hσ⟩
  · rw [mul,hS,hZ,one_mul]
  · rw [mul,mul,hZ,hS,hU,mul_one,mul_one]
  · intro W W' a
    exact (g.op_change j a (merge_nat n.inv (D.map a))).trans (hr a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
