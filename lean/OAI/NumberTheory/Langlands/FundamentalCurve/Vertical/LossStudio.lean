module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SurfaceH
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Good.StampMask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothReady
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Good.SeatComplete
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.LitBy.ScreenSeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Certificate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SendDark
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskMove

/-!
# Cohomology and pencil production for loss scenes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Screen Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [KernelAPI] [PenaltyAPI] [HaveTiltTrick]

omit [KernelAPI] [PenaltyAPI] [HaveTiltTrick] in
private theorem emb_mask_loss {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    (A : T.Atlas) [A.Valid] (m : Move T x y) (hm : m.shift x = 1)
    {w} (hw : 0 ≤ w) (p : Pattern T x) :
    m.emb (mask A hw p.loss) = mask A hw (m.pat p).loss := by
  apply Move.emb_mask
  · intro i
    ext a
    rw [Profile.right_apply, Pattern.loss_apply, Pattern.loss_apply, m.pat_diag]
    simp [Move.factor, hm]
  · intro j hj
    ext a
    simp [Pattern.loss_apply, m.pat_off p hj]

variable [Serre.Available.{0}] [Film.Studio] [OpticAPI]

theorem simultaneous_of (h : SurfaceTheorem T) : Simultaneous T := by
  intro A _ _ D good
  let S := fun {J : Type} [Finite J] (y : J) L => D.cat y L .loss
  have g {J : Type} [Finite J] (y : J) (L) : (S y L).Good := (good.scene y L _).good
  have rooms {J : Type} [Finite J] (y : J) L :
      ∃ b : (S y L).Booth (S y L).seat, ∀ {w} (hw : 0 < w) p X,
        b.Stamp A hw (((S y L).bundle X).dark ((S y L).line p))
          ((T.prod J).ten.cyl X (mask A hw.le p.pat.loss)) := by
    obtain ⟨e,d,he,hd⟩ := h.2 y
    obtain ⟨r,k⟩ := (good.scene y L .loss).witness d
    exact ⟨_, (g y L).stamp_mask k A⟩
  let b := fun {J : Type} [Finite J] (y : J) L => (rooms y L).choose
  have stamp {J : Type} [Finite J] (y : J) L {w} (hw : 0 < w) (p) (X) :
      (b y L).Stamp A hw (((S y L).bundle X).dark ((S y L).line p))
        ((T.prod J).ten.cyl X (mask A hw.le p.pat.loss)) := (rooms y L).choose_spec hw p X
  have {J : Type} [Finite J] (y : J) (L) := (g y L).coherent
  have {J : Type} [Finite J] (y : J) (L) := (g y L).seat.complete
  have {J : Type} [Finite J] (y : J) (L) : ((b y L).film A).Ready := by
    apply (b y L).ready A (g y L).minus
    rintro X _ ⟨p,rfl⟩ w hw
    exact ⟨_, stamp y L hw p X⟩
  let p := fun {J : Type} [Finite J] (y : J) L => Film.edit ((b y L).film A)
  have comp {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {L M : T.Level}
      (le : L ≤ M) (m : Move T x y) (hm : m.shift x = 1) {f}
      (hf : (S x L).Tracks (S y M) le le_rfl m f) (e : Seat.Change (S x L).seat (S y M).seat f) :
      (S x L).Matches (S y M).toScreen (p x L).c (p y M).c e := by
    refine (b x L).matches_across A (b y M) e (g x L).minus m.emb hf.cut ?_ ?_
    · intro w hw X a
      calc
        _ = A.Γ (m.f x) hw.le (m.emb a) := congrArg (fun z => A.Γ z hw.le (m.emb a)) m.maps.symm
        _ = _ := by rw [m.emb_eq, m.emb_eq, A.Γ_reindex, A.Γ_act hm]
    · rintro X _ ⟨P,rfl⟩ w hw
      refine ⟨_, stamp x L hw P X, ?_⟩
      rw [f.sub_dark X ((g x L).line_nonpos P), hf.line, m.emb.app_cyl, emb_mask_loss A m hm]
      exact stamp y M hw _ _
  refine ⟨(fun y L => (p y L).c), ?_, comp⟩
  intro J inst y L
  refine ⟨Booth.correct (p y L), ?_, ?_, fun u hu => comp le_rfl (.motion u) hu⟩
  · have := (b y L).lit.neutralTensor
    exact (p y L).rr.pencil (p y L).good (p y L).koszul NeutralTensor.unit.obj (b y L).dense
  · intro w hw P X
    exact Booth.Stamp.read (p y L) (stamp y L hw P X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
