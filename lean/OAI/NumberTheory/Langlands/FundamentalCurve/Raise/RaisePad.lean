module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Attach
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PadShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing.PairingSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.PairingBased

/-! # Raise survives tensoring on padding -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Raise

open ArithmeticIntersections Arith ED
open scoped Ac

noncomputable section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool} {I d : Type} [Fintype d]

def lined (D : Raise I m close d) (J : Padding I m close) : Raise I m close d :=
  { D with X := fun i => (D.X i).tensor (J.J i), c := D.c + J.c }

variable {U : UFrame I} {S : Arith} {p : Passage U (fun _ => R) S} [LiftRules p]
variable {s : Scalar S} [S.Compatible] [DeviationAPI]
variable {D : Raise I m close d} {J : Padding I m close}

local notation "H" => m.horiz close

private lemma line
    {f g k : I → AddMap (H).R R}
    {mf : ∀ i, (f i).Mover (H).F R.nInclT} {mk : ∀ i, (k i).Mover (H).F R.nInclT}
    (t : ∀ i, AddMap.Pairing (mf i) (g i) (mk i))
    {A} {r : Width d → ℝ}
    (ha : Lands p (fun i => (D.X i).post (f i)) A)
    (af : ∀ W, Bundle.Firm (R := S) (A W) (r W))
    (hb : ∃ B : S.Bundle, B.Neutral ∧ B.rank = 1 ∧ Nonempty
      (Bridge p (fun i => (g i).bundle (J.J i)) B)) :
    ∃ B : S.B, 0 < brank B ∧ Lands p (fun i => ((D.lined J).X i).post (k i))
      (A.post (tRight B)) ∧ ∀ W, Bundle.Firm (R := S) (A.post (tRight B) W) (r W) := by
  obtain ⟨B,h,n,⟨b⟩⟩ := hb
  obtain ⟨a⟩ := ha
  have bp : 0 < B.rank := n.symm ▸ zero_lt_one
  refine ⟨B,bp,⟨⟨fun W => (a.bridge W).attach t b, ?_⟩⟩,?_⟩
  · exact fun e => Bridge.attach_lifts t _ _ b (fun i => (D.X i).rel e) (a.lifts e)
  intro W
  have hf : B.Firm 0 := ⟨n,B.neutral_iff_dAbs.mp h⟩
  have := (af W).tensor hf
  rw [add_zero] at this
  exact this

lemma line_twist
    (j : J.Valid p D.v)
    {A} {r : Width d → ℝ}
    (ha : Lands p D.twist A)
    (af : ∀ W, Bundle.Firm (R := S) (A W) (r W)) :
    ∃ B : S.B, 0 < brank B ∧ Lands p (D.lined J).twist (A.post (tRight B)) ∧
      ∀ W, Bundle.Firm (R := S) (A.post (tRight B) W) (r W) :=
  line (D := D) (J := J)
    (mf := fun i => m.twistMover close D.v (D.c i))
    (mk := fun i => m.twistMover close D.v (D.c i + J.c i))
    (fun i => (H).realize.pairing.seq
      (D.v.pairing R.nInclT _ _ _ (add_div (D.c i) (J.c i) _).symm))
    ha af j.twist

lemma line_moved
    (j : J.Valid p D.v)
    {z : I → TimeGroup G} {t} (hz : Filter.Tendsto z U.f (nhds t))
    {A} {r : Width d → ℝ}
    (ha : Lands p (D.moved z) A)
    (af : ∀ W, Bundle.Firm (R := S) (A W) (r W)) :
    ∃ B : S.B, 0 < brank B ∧ Lands p ((D.lined J).moved z) (A.post (tRight B)) ∧
      ∀ W, Bundle.Firm (R := S) (A.post (tRight B) W) (r W) :=
  line (D := D) (J := J)
    (mf := fun i => m.movedMover close D.v (D.c i) (z i))
    (mk := fun i => m.movedMover close D.v (D.c i + J.c i) (z i))
    (fun i => (m.D.translate close (z i)).pairing.seq
      ((H).realize.pairing.seq
        (D.v.pairing R.nInclT _ _ _ (by rw [mul_add, add_div]))))
    ha af (j.moved hz)

lemma Valid.lined (h : D.Valid p s) (hs : s.Valid) (j : J.Valid p D.v) :
    (D.lined J).Valid p s := by
  refine ⟨h.zero, ?_⟩
  obtain ⟨A,ha,ax,af⟩ := h.lands
  obtain ⟨B,bp,hb,bf⟩ := line_twist j ha af
  exact ⟨_,hb,ax.spect hs bp,bf⟩

variable [Division.Laws] [PencilExtension.{0}]

lemma Reference.lined {x w a} (h : D.Reference p s x w a)
    (hs : s.Valid) (j : J.Valid p D.v) :
    (D.lined J).Reference p s x w a := by
  refine ⟨h.lands,h.continuous,?_⟩
  intro z r hz
  obtain ⟨A,ha,ax,af,e⟩ := h.pair hz
  obtain ⟨B,bp,hb,bf⟩ := line_moved j hz ha af
  exact ⟨_,hb,ax.spect hs bp,bf,by rw [ax.vec_spect hs bp]; exact e⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Raise
