module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Room
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Mounting with room
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
open ED
variable [Division] [Algebra K0 B.k]

@[expose] public section

class Barrack (L : T.Level) : Prop where
  mount {d : Type} [Fintype d] {ι : Type} [Countable ι] {A : Diagram d L.H.B} :
    L.hScalar.Horizontal A → ∀ X : L.Spool, X.h.rank = brank (A 0) →
    ∀ G : ι → L.H.Bundle,
    ∃ (Z : L.Spool) (p : L.Plaque (A.post (tRight Z.h.inB))),
      Z.h.rank = 1 ∧ p.tag = (X.tensor Z).tag ∧ ∀ i, Roomy Z (G i)
  spool (r : ℝ) : 0 ≤ r → ∃ X : L.Spool, X.h.rank = r

end

public theorem barrack [L.Stock] [L.CoreScores] [L.wires.AmpPack]
    (hv : L.hScalar.Valid) (hs : L.hScalar.StrictFraming L.scalarHom) : L.Barrack where
  spool r h :=
    let ⟨U,h⟩ := Stock.any_rank (L := L) r h
    ⟨.hard L U,h⟩
  mount := by
    intro d _ ι _ A h X hx G
    obtain ⟨S,hS,⟨i,hi⟩,r⟩ := room_main (A := A 0) hx.symm G
    obtain ⟨U,hU,t,ht⟩ := Stock.diffuse_spect (L := L)
    let Y := Spool.hard L U
    let Z := S.tensor Y
    let V := X.tensor Z
    have rz : Z.h.rank = 1 := (L.H.rank_tensor _ _).trans (by
      change S.h.rank * (L.wire U).rank = _
      rw [hS,hU,one_mul])
    have posS : 0 < brank S.h.inB := lt_of_lt_of_eq zero_lt_one hS.symm
    obtain ⟨g,C,ρ,p,-,hg,hr,-,hρ,-⟩ :=
      hs (h.spect hv posS) ht (X := L.wire V.tag)
        (((hi.tensor Y.h.strictIso_refl).trans (X.h.strictIso_tAssoc S.h Y.h)).trans
          (Bundle.strictIso_mapIso _ _ (L.H.obj.iso V.link)))
    let D := A.post (tRight Z.h.inB)
    let j (W) : IsoA (D W) ((A W ⊗ₒ S.h.inB) ⊗ₒ Y.h.inB) := (tAssoc ..).symm
    refine ⟨Z,⟨V.tag,g.change j,C,p,ρ,
      h.spect hv (lt_of_lt_of_eq zero_lt_one rz.symm),hg.change j,?_,hρ⟩,
      rz,rfl,fun n => (r n).tensor Y⟩
    intro W W' a
    refine (g.op_change j a ?_).trans (hr a)
    change A.map a ▷ₐ (S.h.inB ⊗ₒ Y.h.inB) ≫ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ (A.map a ▷ₐ S.h.inB) ▷ₐ Y.h.inB
    rw [← tMap_aid S.h.inB Y.h.inB,tAssoc_inv_nat]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
