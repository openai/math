module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Staged amplification
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {d : Type} [Fintype d] {D : Set (Width d)}

public lemma Natural.sendLip {C : Ac} [Tensor C] {R S : Arith}
    {F : TFun C R.B} {G : TFun C S.B} (m : BasedTMap F G)
    {A : Diagram d C} {B : Diagram d R.B}
    {u : ∀ W, Mor (F (A W)) (B W)} (h : (A.post F.toAF).Natural B D u) :
    (A.post G.toAF).Natural (B.post m.bundleAF) D
      (fun W => ((Lip.mk (F := F) _ (u W)).send m).arrow) :=
  have k : (A.post G.toAF).Natural ((A.post F.toAF).post m.bundleAF) D
      (fun W => (m.iso.app (A W)).inv) :=
    fun _ _ _ _ f => m.iso.inv_natural (A.map f)
  k.seq (h.post _)

lemma pairNat {C C' : Ac} [Tensor C] [Tensor C'] (F : TFun C C')
    (A : Diagram d C) (Z : C) :
    ((A.post (tRight Z)).post F.toAF).Natural
      ((A.post F.toAF).post (tRight (F Z))) D (fun W => (F.mul (A W) Z).inv) :=
  fun _ _ _ _ f => IsoA.inv_natural (F.mul_nat_right (A.map f) Z)

lemma swapRight {C C' : Ac} [Tensor C] [Tensor C'] (F : TFun C C')
    (A : Diagram d C) {Z : C} {Z' : C'} (i : IsoA (F Z) Z') :
    ((A.post (tRight Z)).post F.toAF).IsoOn ((A.post F.toAF).post (tRight Z')) D := by
  have h := pairNat (D := D) F A Z
  refine (h.isoOn (fun _ _ => IsoA.inv_isIso _)).trans ?_
  apply IsoOn.mk (fun W _ => (IsoA.refl (F (A W))).tensor i)
  intro W V _ _ a
  change F.map (A.map a) ▷ₐ _ ≫ₐ _ ◁ₐ i.hom = _ ◁ₐ i.hom ≫ₐ F.map (A.map a) ▷ₐ _
  rw [wr_seq_wl,wl_seq_wr]

end OAI.NumberTheory.Langlands.ED.Diagram

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level


open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {D : Set (Width d)}

namespace Libretto

variable (s : L.Libretto d) (Z : B.R.N)

@[expose] public def pad : L.Libretto d where
  wire := s.wire.post (tRight Z)
  cap := s.cap.post (tRight ((L.horiz false).F Z))
  slot := s.slot.post (tRight ((L.horiz false).F Z))
  u W := ((s.anchor W).pad Z).arrow
  v W := ((s.actor W).pad Z).arrow

public lemma mass_pad (hz : (L.wire Z).rank = 1) : (s.pad Z).mass = s.mass :=
  (brank_tensor ..).trans ((congrArg (s.mass * ·) hz).trans (mul_one _))

lemma iso_pad :
    (s.pad Z).tape.IsoOn (s.tape.post (tRight ((L.horiz false).F Z))) D :=
  Diagram.swapRight _ _ (.refl _)


variable {s Z}

public lemma Reads.pad (h : s.Reads D) (hz : (L.wire Z).rank = 1) :
    (s.pad Z).Reads D where
  slot := h.slot.spect h.tape.valid (lt_of_lt_of_eq zero_lt_one hz.symm)
  tape := ⟨h.tape.valid, h.tape.upper,
    (h.tape.spect _).pencil.iso h.tape.effective (iso_pad _ _).symm⟩
  cap := h.cap.spect _
  epi W w := (h.epi W w).pad Z
  u := (Diagram.pairNat _ _ _).seq (h.u.post _)
  v := (Diagram.pairNat _ _ _).seq (h.v.post _)

variable {e : Type} [Fintype e] {G : Diagram e L.H.B} {W : Width (d ⊕ e)}
variable {S : Set L.Z} {c : L.Z → ℝ} {δ : ℝ} [L.Outlook]

public lemma Budget.left (h : s.Budget D G W S c δ) (hz : (L.wire Z).rank = 1) :
    (s.pad Z).Budget D G W S c δ := by
  obtain ⟨b,d,g,hc,ht,k⟩ := h
  have hd : bdeg ((L.horiz false).F Z) = 0 := (L.wire_neutral Z).obj.deg
  have v : L.hScalar.Valid := Outlook.valid
  unfold Budget
  rw [mass_pad _ _ hz]
  refine ⟨b,d,g,hc.left v hz hd,(ht.left v hz hd).congr (iso_pad ..).symm .refl,
    fun z hz' => ?_⟩
  let m := L.D.translate false z
  obtain ⟨a,j,l,bound⟩ := k z hz'
  exact ⟨a,j,(l.left v hz hd).congr
    (Diagram.swapRight m.bundleT _ (m.iso.app Z)).symm .refl,bound⟩

public lemma Budget.right (h : s.Budget D G W S c δ) {Y : L.Spool} (hy : Y.h.rank = 1) :
    s.Budget D (G.post (tRight Y.h.inB)) W S c δ := by
  obtain ⟨b,d,g,hc,ht,k⟩ := h
  have hd : bdeg Y.h.inB = 0 :=
    (bdeg_iso Y.link).trans (L.wire_neutral Y.tag).obj.deg
  have v : L.hScalar.Valid := Outlook.valid
  refine ⟨b,d,g,hc.right v hy hd,ht.right v hy hd,fun z hz => ?_⟩
  obtain ⟨a,j,l,bound⟩ := k z hz
  exact ⟨a,j,l.right v hy hd,bound⟩

end Libretto
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
