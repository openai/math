/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Ticket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

/-- Selected Deck station with forward cone. -/
structure Cable (S : V.Pt) (a : Bay) : Prop extends D.Ticket S a 180 where
  qd {h d} (w : a.At 180 h d) {h' d'} (w' : a.At 180 h' d') {c c'}
      (x : Center c) (y : Center c') :
    D.quoteD S h d c c' =ₐ[rQ 180] D.quoteD S h' d' c c'

variable {D} {S : V.Pt} {a : Bay} {i} {h : Hist} {d e : Duet}

namespace Ticket

variable (p : D.Ticket S a i)
include p

/-- The bid is fixed even between two clock pairs with equal sum,
if both sides of a level step are in the basin. -/
theorem conservation (w : a.At i h d) (z : a.At i h e) (adj : Adjacent d e)
    {c c'} (x : Center c) (y : Center c')
    (sum : ifst c + isnd c = ifst c' + isnd c') :
    D.quoteBid S h d c =ₐ[rQ 190] D.quoteBid S h e c' := by
  have u : Cross h d e := ⟨p.toClear.ok_at w,adj,w.free,z.free⟩
  obtain ⟨_,t⟩ := Tilt.iff_sum.mpr sum
  trop [p.bid w z x,p.bid w z y,p.coupling.step_bid u x y t,p.coupling.step_bid u y x t.rev]

theorem matched (w : a.At i h d) (z : a.At i h e) (adj : Adjacent d e)
    {t c c'} (x : Center c) (y : Center c') (g : Tilt t c c') :
    D.MatchBid S h d e t c c' :=
  ⟨x,y,g,p.conservation w z adj x y (Tilt.iff_sum.mp ⟨t,g⟩)⟩


theorem lift_d (w : a.At i h d) (z : a.At i h e) (adj : Adjacent d e) {t c b c' b'}
    (x : Center c) (y : Center b) (k : Tilt t c b)
    (x' : Center c') (y' : Center b') (k' : Tilt t c' b') :
    D.quoteD S h e b b' ≤ₐ[rQ 190] D.quoteD S h d c c' :=
  p.coupling.step_d ⟨p.toClear.ok_at w,adj,w.free,z.free⟩
    (p.matched w z adj x y k) (p.matched w z adj x' y' k')

private theorem move {v} (w : a.At i h d) (z : a.At i (h.snoc v) d)
    {c} (x : Center c) :
    Close (rQ 190)
      (D.stepMap h v (D.quoteEnd S h d c))
      (D.quoteEnd S (h.snoc v) d c) := by
  refine (p.coupling.toEngine.step_trade (p.toClear.ok_at z)
    ((fresh_both _ _ c).mpr z.free) (by simpa) deck_rev).close ?_ on_tip
  have e := p.bid w z x
  unfold quoteBid Instrument.bid at e
  trop

theorem mono {b k} (w : a.Basin i b) (z : a.Basin i k) (s : b.Step k)
    {c c'} (x : Center c) (x' : Center c') :
    D.quoteD S k.root k.sample c c' ≤ₐ[rQ 190] D.quoteD S b.root b.sample c c' := by
  have o := p.toClear.ok w
  have t := z.at_sample (p.toClear.ok z)
  rcases s with ⟨g,f⟩|⟨v,g,f⟩
  · rw [g] at t ⊢

    exact p.lift_d (w.at_sample o) t (by simpa [Adjacent,Bay.ht] using f)
      x x (Tilt.same _) x' x' (Tilt.same _)
  rw [g] at t ⊢
  have u := w.at_duet (by simp [f]) (t.free.of_prefix (b.root.snoc_prefix v))
  rw [p.coupling.toEngine.qd_sample o (by simp [f]) u.free]
  unfold quoteD
  trop [(p.move u t x).d (p.move u t x'),
    D.step_d b.root v (D.quoteEnd S b.root k.sample c) (D.quoteEnd S b.root k.sample c')]

end Ticket

theorem Coupling.deployed (p : D.Coupling S) : ∃ a, D.Cable S a := by
  obtain ⟨a,q⟩ := p.ticket
  have ses {b} (w : a.Basin 190 b) (c) :=
    p.toEngine.pair (q.toClear.ok w) (Bay.sample_free (q.toClear.ok w))
      (dial_center c) deck_damp
  have near {b} (w : a.Basin 190 b) {c d} (k : DialNear 180 c d) :
      Close (rQ 180)
        (D.quoteEnd S b.root b.sample (dial c))
        (D.quoteEnd S b.root b.sample (dial d)) := by
    unfold quoteEnd endpt
    xrtrop [(ses w c).clock_d (ses w d) (k.close _) tip,(delta_small 180).1]
      unfold [rQ,tip]
  obtain ⟨b,sub,fix⟩ :=
    ((dialMesh 180).prod (dialMesh 180)).picker (show 180+2 < 190 by decide)
      (a:=a)
      (fun e r => D.quoteD S e.root e.sample (dial (ifst r)) (dial (isnd r)))
      (by legal)
      (by code_via [(D.codeStart S).pull Bay.root, Bay.codeSample]
          intro i j e g
          unfold quoteD quoteEnd endpt; rw [e,g])

      (by
        intro e w r
        unfold quoteD quoteEnd endpt
        have z := Zoom.final_good.terminal_on
        xrtrop [(ses w (ifst r)).diameter (ses w (isnd r)) (by simp [both]) z z] unfold [rQ])
      (fun _ w _ _ k => (near w k.1).d (near w k.2))
      (fun _ w _ z s _ => q.mono w z s (dial_center _) (dial_center _))

  refine ⟨b,q.shrink sub,?_⟩
  intro h d w h' d' w' c c' x y
  have t := fix _ w.loc _ w'.loc (ipair c c')
  rw [p.toEngine.qd_sample (q.toClear.ok (sub _ w.loc)) (d:=d) (by simp)
        (by simpa using w.free),
      p.toEngine.qd_sample (q.toClear.ok (sub _ w'.loc)) (d:=d') (by simp)
        (by simpa using w'.free)] at t
  simpa [x.dial,y.dial] using t

end OAI.NumberTheory.RankCircuits.Harp.Instrument
