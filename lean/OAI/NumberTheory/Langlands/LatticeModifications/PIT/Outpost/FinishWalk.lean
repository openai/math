module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SignalFog
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.VerticalPass

/-!
Walks to Runs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Tariff Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {s : Station I}
    {p : Lamps M} {d : Duplex p D} {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    {k : Kite.Provider M} {z : Entry I D} {h : Heading D ι}
    [Serre.Available.{0}]

open Track

theorem Outpost.runs (w : Outpost s d h k)
    (f : ∀ j, StepOp (Y j) E) (u : Schedule.SetUp s z Y E)
    (q : WalksFee s d h z.width z.yaw f) :
    RunsFee s s.Open d h z.width z.yaw (fun j => Op.ofStep (f j)) where
  raises := q.raises
  pay {x a} live j c A m mark openA fit r t vr vt := by
    have b : Site s x A m := ⟨mark,openA⟩
    let B := Tariff.base r
    have bo := b.ord w.toAdjusted vr
    have b' := b.root w.toAdjusted vr
    have fit' := fits_left fit (base_sub vr)
    have live' := q.raises _ _ live
    have p₁ := fromBase b vr
    have p₂ := along b vr fit
    have low := p₁.liftB_mobile w.toAnchor u.rank b' b (w.protect live c)
      (plainAuth M bo.plain) vr
    have high := p₂.liftB_mobile w.toAnchor u.rank
      (b'.more w.toAdjusted (u.slice j).toExtra (w.rates.white live') fit')
      (b.more w.toAdjusted (u.slice j).toExtra (w.rates.white live') fit)
      (w.protect live' c)
      (plain_add bo.plain (q.plain j)) vt
    have price := q.pay live j c B m bo fit'
    have sq := p₁.square p₂
      (fit'.disj.mono fun _ d => (deg_union d).symm)
      (fit.disj.mono fun _ d => (deg_union d).symm) p (f j)
    exact (low.edge high sq).mp ((reach_plain s _ _ (f j) B (addenda B (Y j)) m).mpr price)
  cube x a live A m mark openA fit r vr k := by
    have b : Site s x A m := ⟨mark,openA⟩
    obtain ⟨e,ve⟩ := b.auth w.toAnchor.wealth
    let B := Tariff.base e
    have bo := b.ord w.toAdjusted ve
    have p₁ := steppe b fit
    have fit' := fits_left fit (base_sub ve)
    have p₂ := steppe (b.root w.toAdjusted ve) fit'
    have good v := w.rates.zone (live v)
    have lit v := w.rates.white (good v)
    have vg := receives_plain (M:=M) bo.plain q.plain
    have pass v := along b ve (p₁.fits_plus (u.vertex v))
    have mob v c := (pass v).liftB_mobile w.toAnchor u.rank
      (p₂.more w.toAdjusted (u.vertex v) (lit v))
      (p₁.more w.toAdjusted (u.vertex v) (lit v))
      (w.protect (good v) c) (vg v trivial) (vr v)
    have price := q.cube x a live B m bo fit' k
    have price' := (read_plain s _ _ f B m k).mpr price
    refine (Fog.mobile_gap (fun _ => True) _
      (fun v _ => mob v false) (fun v _ => mob v true)
      ?_ k (fun _ _ _ => trivial)).mp price'
    intro v t _ _ g
    have patch := patches_of u.disj g
    exact (pass v).square (pass t)
      (p₂.shift (u.vertex v) (u.vertex t) patch)
      (p₁.shift (u.vertex v) (u.vertex t) patch) p _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
