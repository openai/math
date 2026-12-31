module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Barrack
public import OAI.NumberTheory.Langlands.StageBand
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Raised flags after a hard spectator
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED

variable [Division] [Algebra K0 B.k]
variable [L.Barrack]

public lemma flag_up {d : Type} [Fintype d] {A : Diagram d L.H.B}
    (v : L.hScalar.Valid) (ha : L.hScalar.Horizontal A)
    (X : L.Spool) (hx : X.h.rank = brank (A 0))
    {ι : Type} [Countable ι] (G : ι → L.H.B) :
    ∃ (Z : B.R.N) (p : L.Plaque (A.post (tRight ((L.horiz false).F Z)))),
      (L.wire Z).rank = 1 ∧ p.tag = X.tag ⊗ₒ (show B.R.NG from Z) ∧
      ∀ n, Nonempty (Cuff (G n ⊗ₒ (L.horiz false).F Z)) := by
  obtain ⟨Y,p,r,e,h⟩ := Barrack.mount ha X hx G
  let Z : B.R.N := Y.tag
  have s : brank ((L.horiz false).F Z) = 1 :=
    (brank_iso Y.link.symm).trans r
  let D := A.post (tRight ((L.horiz false).F Z))
  let D' := A.post (tRight Y.h.inB)
  let j (W) : IsoA (D W) (D' W) := (IsoA.refl (A W)).tensor Y.link.symm
  refine ⟨Z,⟨p.tag,p.g.change j,p.C,p.p,p.act,
    ha.spect v (s.symm ▸ zero_lt_one),p.strict.change j,?_,p.strictAct⟩,
    s,e,?_⟩
  · intro W W' a
    refine (p.g.op_change j a ?_).trans (p.reads a)
    change A.map a ▷ₐ _ ≫ₐ _ ◁ₐ Y.link.inv =
      _ ◁ₐ Y.link.inv ≫ₐ A.map a ▷ₐ _
    erw [wr_seq_wl,wl_seq_wr]
  · intro n
    obtain ⟨Q,k,hk⟩ := h n
    let S := Q.tensor Y
    let c : Cuff (G n ⊗ₒ Y.h.inB) :=
      ⟨S.tag,_,hk.trans (Bundle.strictIso_mapIso _ _ (L.H.obj.iso S.link))⟩
    exact ⟨c.pull ((IsoA.refl (G n)).tensor Y.link.symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
