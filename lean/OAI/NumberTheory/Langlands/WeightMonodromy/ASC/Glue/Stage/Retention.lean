module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Shift
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Bracket
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Latch preservation by (normalized) response
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

namespace Stage

variable {B : Alphabet} {U : Twist b B} {V : Twist b (A.prod B)}

theorem deepen_run (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A A) (d : S.Flag A) (h : S.run p d = d)
    {n : ℝ≥0} (hn : 0 < (n:ℝ)) (m : ℝ) :
    S.run p (deepen n m d) = deepen n m d := by
  refine Score2.ext (funext (fun t ↦ ?_))
  rw [Rack.ge_run, deepen_ge hn, ← Rack.ge_run, h]

theorem deepen_twin (d : S.Flag A) (c : S.Flag B) {n : ℝ≥0} (hn : 0 < (n:ℝ))
    (m s t : ℝ) :
    TwinBand S.screen ((deepen n (m+s) d).ge t)
      ((deepen n m (S.screen.adjoin d c)).ge t) (c.ge s) (c.ge s) := by
  rw [deepen_ge hn, deepen_ge hn, ← sub_sub]
  exact twin_adjoin _ _ _ _ _

variable [Ambient R] [Full R] [Trimmed R] [PeelAPI] [ResponseAPI]
variable (g : Stage P D) (hl : StairLaw F)
  (ht : Ready T) (hu : U.bundle.Neutral) (hv : Ready V) (hc : Couple T U V)
  (hx : X.side = .high) (pos : 0 < X.mass)
  (c : S.Flag B) (clear : ∀ s, U.bundle.Clear (b.trait (c.ge s)))
  {ι : Type} [Fintype ι] (G : Grid X ι) (d : ι → S.Flag A) (hd : ∀ i, (d i).InRange 0 1)
  (hp : Payload K X.thick Y.thick)

include g hl ht hu hv hc hx pos clear hd hp

theorem bracket {n : ℝ≥0} (hn : 0 < (n:ℝ)) (m s t : ℝ)
    (hs : 0 ≤ m+s) (hle : 1 + (m+s) ≤ n) :
    TwinBand (F.slot Y)
      (((answer D T (G.table F d) Y).scale X.mass⁻¹).ge (t-s))
      ((answer D V ((G.expand g.energy n).table F
        (fun i ↦ deepen n m (S.screen.adjoin (d i) c))) Y).ge ((t+m)*X.mass))
      (c.ge s) (c.ge s) := by
  rw [Score2.toScore_scale, Score.ge_scale _ (inv_pos.mpr pos), div_inv_eq_mul,
    ← g.deepen_answer hl hx G d hd hn hs hle ht hp,
    ← add_mul, show (t-s) + (m+s) = t+m by ring]
  exact g.sandwich hc hu (g.ignite ht _ _) (g.ignite hv _ _) (clear s) (clear s)
    (TwinBand.table g.slot _ (fun i r ↦ deepen_twin _ _ hn m s r))
    (payload_stretch n hp) _

/-- Suppose a gate fixes each depth plus a cold (twisted-clear) flag
on another alphabet. Then it fixes the normalized response plus
the same cold flag, provided it's a twisted integral isomorphism
in these joint letters. -/
theorem retention (e : (A.prod B).Gate (A.prod B))
    (he : V.bundle.Fits V.bundle (b.r.iso e).bdlGen)
    (hfix : ∀ i, S.run e.port (S.screen.adjoin (d i) c) = S.screen.adjoin (d i) c) :
    let z := (F.slot Y).adjoin ((answer D T (G.table F d) Y).scale X.mass⁻¹) c
    (F.slot Y).run e.port z = z := by
  refine stable_adjoin _ _ _ _ (fun t s u ↦ ?_)
  obtain ⟨m, hm⟩ := exists_gt (max |s| |u|)
  have hs := abs_lt.mp (lt_of_le_of_lt (le_max_left ..) hm)
  have hu' := abs_lt.mp (lt_of_le_of_lt (le_max_right ..) hm)
  let n : ℝ≥0 := ⟨1 + 2*m, by linarith⟩
  have hn : 0 < (n:ℝ) := by change 0 < 1 + 2*m; linarith
  have hb := g.bracket hl ht hu hv hc hx pos c clear G d hd hp hn m
  refine ⟨_, ?_, hb s t (by linarith) (by change _ ≤ 1+2*m; linarith),
    hb u t (by linarith) (by change _ ≤ 1+2*m; linarith)⟩
  refine g.answer_gate e he (g.ignite hv _ _) ?_ (payload_stretch n hp) _
  rw [push_table g.slot]
  exact congrArg _ (funext (fun i ↦ deepen_run _ _ (hfix i) hn m))

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
