module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchMirror
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchHandle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchWeight
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-! # Transport parcel to a wire -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}


variable {L : T.Level}

def Ticket (a b : L.CompactPt → ℝ) (U V : L.H.Bundle) : Prop :=
  V.rank = 1 ∧ ∃ f, U.Strict V f ∧ f.IsIso ∧ Band L 1 (fee U V f) a b

namespace Ticket

variable {a b : L.CompactPt → ℝ} {U V W : L.H.Bundle}

theorem src (h : Ticket a b U V) : U.rank = 1 :=
  let ⟨v,_,_,i,_⟩ := h
  (L.H.rank_iso i.iso).trans v

variable [Dial.Normal L] [L.CompactLaws]

section
variable [SlopeKit B.R]

theorem amplify (h : Ticket a b U V) (one : W.rank = 1) :
    Ticket a b (U.tensor W) (V.tensor W) := by
  obtain ⟨v,f,g,i,k⟩ := h
  refine ⟨?_,_,g.wr W,(tRight _).map_isIso i,k.mirror (fun c e => ?_)⟩
  · exact (L.H.rank_tensor ..).trans (show V.rank * W.rank = 1 by rw [one,v,mul_one])
  · rw [e.wr g W,one,mul_one]

theorem pre (h : Ticket a b U V) {e} (he : W.StrictIso U e) :
    Ticket a b W V :=
  let ⟨v,_,g,i,k⟩ := h
  ⟨v,_,he.hom.seq g,e.hom_isIso.seq i,k.mirror (fun _ d => d.pre g he)⟩

theorem post (h : Ticket a b U V) {e} (he : V.StrictIso W e) :
    Ticket a b U W :=
  let ⟨v,_,g,i,k⟩ := h
  ⟨(L.H.rank_iso e.symm).trans v,_,g.seq he.hom,i.seq e.hom_isIso,
   k.mirror (fun _ d => d.post g he)⟩

theorem wire (h : Ticket a b U V) (co : L.Compress) :
    ∃ X, Ticket a b (L.wire X) (L.wire X) := by
  obtain ⟨S,s,_,e⟩ := co.fit V (tUnit _) (h.1.trans B.R.rank_unit.symm)
  have t := (h.amplify ((L.wire_rank _).trans s)).post e
  obtain ⟨N,n,_,e'⟩ := co.fit (U.tensor (L.wire S)) (tUnit _ ⊗ₒ S)
    (t.src.trans (t.1.symm.trans (L.wire_rank _)))
  exact ⟨_, ((t.amplify ((L.wire_rank _).trans n)).pre e'.symm).post
    (Bundle.strictIso_mapIso _ _ (L.H.obj.iso (L.wireMul _ _)))⟩

end

theorem of_parcel [SlopeTensor B.R] (co : L.Compress)
    (sizes : ∀ m, 0 ≤ m → ∃ X : B.R.N, r B X = m)
    (h : Parcel L a b) :
    ∃ X, Ticket a b (L.wire X) (L.wire X) := by
  obtain ⟨V,D,d,v,_,k⟩ := h.normalize sizes
  obtain ⟨u,rfl,⟨e⟩⟩ := d.kernel
  suffices Ticket a b u.src u.tgt from this.wire co
  refine ⟨v,u.hom,Bundle.strict_map ..,u.hom_iso,?_⟩
  rw [fee_isogeny]
  exact k.mirror (fun _ c => c.iso_eq e)

end Ticket

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

