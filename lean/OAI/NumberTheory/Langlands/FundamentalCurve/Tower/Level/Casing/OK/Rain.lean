module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Wet
public import OAI.NumberTheory.Langlands.ED.Scalar.Stature.Weather
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# The rainfall formula
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h
variable {e ι : Type} [Fintype e] [Fintype ι]
variable (x : ι → d → GaussRat) (y : ι → e → GaussRat)
variable {G : Diagram e L.H.B} {N : Diagram e B.R.B}

variable [L.Outlook] [Division.Laws] [PencilExtension.{0}] [VH]
variable (k : B.heightScalar.Horizontal N) (rN : brank (N 0) = 1)
include k rN

lemma slotBill (hg : l.Badge g) :
    B.heightScalar.Stature Set.univ (c.F.slot w g) N (mixedWidth x y) g.mass
      (g.mass * bdeg (N 0) + (l.slotCost g + (w-g.mass) * g.moment)
        + B.heightScalar.stripCross (c.F.slot w g) N x y) := by
  have hs := Outlook.ambient_valid L
  let := h.setup.arith
  have H := Scalar.Stature.horizontal x y hs
    ⟨hs,Upper.univ,h.valid.slot w hg.ok⟩ k rN
  rwa [h.facts.rank w hg.ok,h.facts.degree w hg.ok,h.valid.score.zero,add_zero] at H

lemma tapeBill (hp : 0 < w) :
    B.heightScalar.Stature (c.F.domain w) (c.F.T w) N (mixedWidth x y) w
      (w * bdeg (N 0) - B.heightScalar.stripDrop (c.F.T w) N (c.F.domain w) x y) := by
  have r := h.facts.tape_rank (h.valid.score.zero_mem hp)
  rw [h.valid.score.zero,add_zero] at r
  let := h.setup.arith
  have H := Scalar.Stature.vertical x y (Outlook.ambient_valid L) (h.facts.vertical hp)
    (hp.trans_eq r.symm) k rN
  rwa [r] at H

variable [ResolutionAPI false] [BasedUniqueAPI] [LevelSourceAPI] [T.Marshal]
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]

public lemma budget (hf : l.Badge f) (hg : l.Badge g) (pos : 0 < f.mass)
    (e : w = f.mass + g.mass)
    (ha : L.hScalar.Horizontal G)
    (iso : (L.realDiagram G).IsoOn N Set.univ)
    {S : Set L.Z} {δ : ℝ}
    (rain : ∀ z, z ∉ S →
      c.F.rain l B.heightScalar w N x y (h.turn f z) g ≤ δ * (z.scale+1) * f.mass) :
    (c.libretto w f g).Budget (c.F.domain f.mass) G (mixedWidth x y) S (h.price f g) δ := by
  have hp : 0 < w := (add_pos_of_pos_of_nonneg pos g.mass_nonneg).trans_eq e.symm
  have mass : (c.libretto w f g).mass = f.mass := h.rank hf.ok 0
  have rd := h.reads hf.ok hg.ok pos e
  have sim := L.D.sub.realize_similarity (Outlook.ambient_valid L) false
  have z := h.valid.score.zero_mem pos
  have sub : c.F.domain f.mass ⊆ c.F.domain w := by
    intro W hW
    change 0 < f.mass + c.F.shift W at hW
    change 0 < w + c.F.shift W
    linarith [g.mass_nonneg]
  have ca := (h.slotBill x y k rN (w := w) hg).congr (h.wetSlot hg.ok).symm iso.symm
  have ta := (h.tapeBill x y k rN hp).congr h.wetTape.symm iso.symm
  have tb := (ta.mono rd.tape.upper.domain sub).reflect x y sim rd.tape ha z
  have r : w = (c.libretto w f g).mass + g.mass := by rw [mass,← e]
  refine ⟨_,_, w * bdeg (N 0) - B.heightScalar.stripDrop (c.F.T w) N (c.F.domain w) x y,
    (ca.mono rd.cap.upper.domain (Set.subset_univ _)).reflect x y sim rd.cap ha z,?_,?_⟩
  · rw [← r]
    exact tb
  · intro z hz
    have sa := (h.slotBill x y k rN (w := w) (h.badge_turn hf z)).congr
      (h.wetTurn hf z).symm iso.symm
    refine ⟨_,_,sa.reflect x y sim
      ((Outlook.tr rd.slot z).family sim.src) ha trivial, ?_⟩
    rw [mass,price,Tape.Label.rebate]
    refine Eq.trans_le ?_ (rain z hz)
    have mz : (h.turn f z).mass = f.mass := Profile.mass_right ..
    rw [mz,Parade.rain,e]
    ring

end Tower.Level.Casing.OK
end OAI.NumberTheory.Langlands.FundamentalCurve
