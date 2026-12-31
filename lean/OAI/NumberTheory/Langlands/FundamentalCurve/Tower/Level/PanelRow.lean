module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RowSong
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingAria
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Move.MatchMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PanelDefect
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-! Obtaining a row move from a parade -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith ED Renewal Filter _root_.Topology
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
  [HaveAria] [B.Valid] [T.Valid] [HaveMatch]
  [Spot B.R] [(lie q).WindowDepth]

theorem row_of_parade
    (h : Host l (T.motion q) B.heightScalar)
    (fixed : FixedClaims l (T.motion q) B.heightScalar)
    {p} (hp : p ∈ t.uses) (v : (lie q).height) :
    (lie q).RowSong p v := by
  intro ε he
  let u : (Unit → ℂ) →ₗ[ℂ] (lie q).height :=
    (LinearMap.proj ()).smulRight v
  let x : Unit → GaussRat := 1
  have y : u (GaussRat.toComplex ∘ x) = v := by
    change GaussRat.toComplex 1 • v = v; rw [map_one, one_smul]
  obtain ⟨F,rr⟩ := fixed.parade (close := true) u
  have guest := h.guest rr.toValid
  obtain ⟨g,tip⟩ := h.tip
  have defect := defect_tip guest rr tip (fun n => (g n).mass) x
  rw [y] at defect
  let m := 2 * ‖v‖ ^ 2
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨n,err,rad⟩ := ((defect.eventually (ge_mem_nhds he)).and
    (HaveAria.radix h.setup tip hp m (half_pos he))).exists
  let L := lie q
  let a := (g n).mass
  let D : Diagram Unit L.H.B := panel F (T.motion q) false a (g n)
  obtain ⟨X,hX⟩ := rad (rr.obj 0) le_rfl hm (w := a)
    (congrArg (a + ·) rr.score.zero)
  have shift : F.shift (twice x) = m := by
    rw [twice,rr.score.smul,rr.shift_eq,score_sq,y]
    simp [m, two_smul ℚ, two_mul]
  obtain ⟨Y,hY⟩ := rad (rr.obj (twice x)) hm le_rfl (w := a)
    (congrArg (a + ·) shift)
  have zero : (lie q).note p 0 = 0 := by ext; simp [note]
  rw [zero] at hX
  have rank : brank (D 0) = brank (D (twice x)) :=
    (guest.rank false a (tip.ok n) _).trans (guest.rank false a (tip.ok n) _).symm
  obtain ⟨Z,pos,mv⟩ := Move.watch rank hX hY
  have hD : L.hScalar.Horizontal D := guest.horizontal false a (tip.ok n) (tip.pos n)
  let W : L.H.B := Z
  have ⟨hE,eq⟩ := spect_defect (h.ball false) hD (Z := W) pos x v
  refine ⟨D.post (tRight W),hE,eq.trans_le err,?_⟩
  have price : (lie q).note p (ε/2) + (lie q).note p (ε/2) = (lie q).note p ε := by
    ext; simp [note]; split <;> simp
  rw [price,add_halves] at mv
  exact mv
