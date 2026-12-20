/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeStart
public import OAI.NumberTheory.RankCircuits.Dynamo.Coupling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp Crystal.Deck
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Bay

theorem codeSample : Code sample := by
  have : topS.Small Level := Scale.small_hFin (by trop)
  have : topS.Small Copy := Scale.small_hFin (by trop)
  exact encodeSmall sample

/-- A station in a basin. -/
structure At (a : Bay) (i : ℕ) (h : Hist) (d : Duet) : Prop where
  loc : a.Basin i (mk h (ifst d))
  free : h.Free d

variable {a b : Bay} {i} {d : Duet}

theorem Basin.at_duet (w : a.Basin i b) (l : ifst d = b.level) (x : b.root.Free d) :
    a.At i b.root d := ⟨by simpa [l],x⟩

theorem Basin.at_sample (w : a.Basin i b) (o : b.root.OK) : a.At i b.root b.sample :=
  w.at_duet b.sample_level (sample_free o)

end Bay

@[internal] def dial (c : Clocks) : Clocks := ipair (clipTime (ifst c)) (clipTime (isnd c))

theorem dial_center (c) : Center (dial c) := by simp [Center,dial,clipTime_le]

theorem Center.dial {c} (x : Center c) : dial c = c := by
  rw [Dynamo.dial,clipTime_eq x.1,clipTime_eq x.2]
  standardize; rfl

def DialNear (i) (c b : Clocks) :=
  |clipTime (ifst c) - clipTime (ifst b)| ≤ delta i ∧
  |clipTime (isnd c) - clipTime (isnd b)| ≤ delta i

theorem DialNear.close {i c b} (n : DialNear i c b) (d) :
    ClockClose (delta i) (both d (dial c)) (both d (dial b)) := by
  simpa [both,dial] using ClockClose.pair (duetRow d 0) (duetRow d 1) n.1 n.2
    (delta_small _).2.2


theorem dialMesh (i) : Mesh i (DialNear i) := (timeMesh i).prod (timeMesh i)

end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck


variable (S : V.Pt)

/-- Clearance conditions in a Deck basin. -/
structure Clear (a : Bay) (i : ℕ) : Prop where
  coupling : D.Coupling S
  low : ∀ b, a.Basin i b → b.ht ≤ QN 199
  echo : ∃ h, D.EchoZone S h ∧ ∀ b, a.Basin i b → h.Zone 260 b.root

structure Ticket (a : Bay) (i : ℕ) : Prop extends D.Clear S a i where
  bid {h d} (w : a.At i h d) {h' d'} (w' : a.At i h' d') {c} (x : Center c) :
    D.quoteBid S h d c =ₐ[rQ 190] D.quoteBid S h' d' c

variable {D S} {a b : Bay} {i j : ℕ}

theorem Coupling.ready (p : D.Coupling S) : ∃ a, D.Clear S a 199 := by
  obtain ⟨h,e⟩ := p.toEngine.rp_pick
  refine ⟨.mk h firstLevel,p,?_,h,e,?_⟩
  · intro b w
    have k := w.2
    have z := w.1.1.len_le
    simp only [Bay.span,Bay.mass,Bay.root_mk,Bay.ht_mk,first_zero] at k z
    xrtrop +cash
  intro b w
  simpa using (Hist.project w).weaken (show 199 < 260 by decide)

theorem Clear.shrink (p : D.Clear S a i) (sub : ∀ e, b.Basin j e → a.Basin i e) :
    D.Clear S b j := by

  obtain ⟨k,x,y⟩ := p.echo
  exact ⟨p.coupling,fun e w => p.low _ (sub e w),k,x,fun e w => y e (sub _ w)⟩

theorem Ticket.shrink (p : D.Ticket S a i) (sub : ∀ e, b.Basin j e → a.Basin i e) :
    D.Ticket S b j :=
  ⟨p.toClear.shrink sub,fun w _ _ w' _ x =>
    p.bid ⟨sub _ w.loc,w.free⟩ ⟨sub _ w'.loc,w'.free⟩ x⟩

theorem Clear.ok (p : D.Clear S a i) (w : a.Basin i b) : b.root.OK := by
  obtain ⟨_,x,y⟩ := p.echo
  exact x.safe ((y _ w).weaken (by decide))

theorem Clear.ok_at (p : D.Clear S a i) {h d} (w : a.At i h d) : h.OK := by
  simpa using p.ok w.loc

namespace Coupling

variable (p : D.Coupling S)
include p

private theorem mono {x y : Bay} (o : x.root.OK) (k : y.root.OK) (s : x.Step y)
    {c} (z : Center c) :
    D.quoteBid S y.root y.sample c ≤ₐ[rQ 199] D.quoteBid S x.root x.sample c := by
  have t := Bay.sample_free k
  rcases s with ⟨e,f⟩|⟨v,e,f⟩
  · rw [e] at t ⊢
    exact p.step_bid
      ⟨o,by simpa [Adjacent,Bay.ht] using f,Bay.sample_free o,t⟩ z z (Tilt.same c)

  rw [e] at k t ⊢
  rw [p.toEngine.qb_sample o (by simp [f]) (t.of_prefix (x.root.snoc_prefix v))]
  exact (p.toEngine.step_trade k ((fresh_both _ _ c).mpr t) (by simpa)
    deck_rev').value_le

theorem ticket : ∃ a, D.Ticket S a 190 := by
  obtain ⟨a,r⟩ := p.ready
  have ses {b} (w : a.Basin 199 b) (c) :=
    p.toEngine.pair (r.ok w) (Bay.sample_free (r.ok w)) (dial_center c) deck_damp
  obtain ⟨b,sub,fix⟩ := (dialMesh 190).picker (show 190+2 < 199 by decide)
    (a:=a) (fun e c => D.quoteBid S e.root e.sample (dial c)) (by legal)
    (by code_via [(D.codeStart S).pull Bay.root, Bay.codeSample]
        intro i j e g
        unfold quoteBid bid; rw [e,g])
    (by
      intro e w c
      unfold quoteBid bid
      xrtrop [(ses w c).value_bounds] unfold [rQ])
    (fun _ w c d n =>
      (ses w c).clock_value (ses w d) deck_rev (n.close _) (delta_small _).1)
    (fun _ w _ w' s c => p.mono (r.ok w) (r.ok w') s (dial_center c))

  refine ⟨b,r.shrink sub,?_⟩
  intro h d w h' d' w' c x
  have t := fix _ w.loc _ w'.loc c
  rw [p.toEngine.qb_sample (r.ok (sub _ w.loc)) (d:=d) (by simp) (by simpa using w.free),
      p.toEngine.qb_sample (r.ok (sub _ w'.loc)) (d:=d') (by simp) (by simpa using w'.free),
      x.dial] at t
  simpa using t

end Coupling
end OAI.NumberTheory.RankCircuits.Harp.Instrument
