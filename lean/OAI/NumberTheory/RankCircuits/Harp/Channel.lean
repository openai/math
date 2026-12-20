/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Broadcast
public import OAI.NumberTheory.RankCircuits.Harp.Swell

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

open ScaleSeq
namespace Harp

theorem htune_sum {I : Obj.{0}} {g G : Scale} [HFinite I] [g.Small I] [G.Small I]
    {f : I → G.R} {v : I → ℝˢ} (lg : g ≤ G) (lf : Legal f) (lv : Legal v)
    (e : ∀ i, (f i).val =ₐ[g.v] v i) :
    (Scale.sum f).val =ₐ[g.v] hsum v := by
  obtain ⟨a,h⟩ := lf.approxRes
  have : hsum (fun i => a i) =ₐ[g.v] hsum v := by
    have m : (hcard I : ℝˢ) ≼ₐ[g.v] 1 := g.small_mod I
    focus_sum
    intro i; rtrop only [lg,h i,e i]
  have m := Scale.sum_approx (g:=fun i => a i) (f:=f) (by legal) h
  refine AlmostEq.trans ?_ this
  rtrop only [lg,m]

variable {E : EC.Env} {q b b' : ℝˢ}

theorem emit_reach (E : EC.Env) (hq : 0 < q) (b) :
    ∃ i : Rung E, EmitAt E q b (hval i) ∧
       octaveTotal E q b ≼ₐ[gS.v] octaveRate E q (hval i) := by
  classical
  have p := octaveTotal_ge E hq.le b
  by_contra! h
  have f : octaveTotal E q b / octaveTotal E q b =ₐ[gS.v] 0 := by
    nth_rw 1 [octaveTotal]
    have : (hcard (Rung E) : ℝˢ) ≼ₐ[gS.v] 1 := by trop
    focus_sum; intro i
    split
    · rename_i e; trop [h i e]
    · trop
  trop

open Archive

theorem fine_total (hq : (master E)⁻¹ ^ 2 ≤ q) (t : gS.Tiny q)
    (h : Thin b) : Fine E gS (octaveTotal E q b) := by
  trop [octaveTotal_ge E (show 0 ≤ q by trop) b,octaveTotal_upper E q b]

theorem spread_total (hq : (master E)⁻¹ ^ 2 ≤ q)
    (_ : Thin b) (h' : Thin b') (w : b ≼ₐ[gS.v] b' + (master E)⁻¹ ^ 2) :
    octaveTotal E q b ≼ₐ[gS.v] octaveTotal E q b' := by
  have p : 0 ≤ q := by trop
  trop [octaveTotal_ge E p b,octaveTotal_ge E p b',
    octaveTotal_lower E hq b',octaveTotal_upper E q b]

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open Classical
variable {s : Rod z.E} {q b : ℝˢ}

/-- One octave's contribution. -/
def channel (s : Rod z.E) (q b : ℝˢ) (i : Rung z.E) : Loss z.Z :=
  if EmitAt z.E q b (hval i)
  then z.duet (up s (hval i)) (octaveTotal z.E q b)
  else 0

@[legal] theorem legal_channel : Legal z.channel := by unfold channel; legal

theorem mute_channel (s q b i) : Loss.Mute z.sounds (z.channel s q b i) := by
  unfold channel; split
  · exact z.mute_duet _ _
  · exact Loss.mute_zero

theorem volume_chord (s q hq b) :
    z.volume (chord s q hq) b = Loss.rsum (z.channel s q b) := by
  rw [volume,Instrument.band_chord,← Loss.rsum_smul (by legal)]
  congr 1; funext i
  rw [Instrument.band_partChord,channel]
  split
  · have := octaveTotal_ge z.E (show 0 ≤ q by trop) b
    exact (z.duet_eq _ (literal_total _ hq _) b).symm
  · ext; rw [Loss.smul_apply,Loss.zero_apply,mul_zero]

/-- Solo resonance on each emitted rung. -/
theorem chamber [z.PitchEngine] {Z} (v : z.Venue gS Z)
    {L hq} (e : Loss.Exposed gS z.sounds (z.volume (chord s q hq) b) L)
    (t : gS.Tiny q) (h : Thin b) (w)
    {i : Rung z.E} (p : EmitAt z.E q b (hval i)) :
    z.Resonates gS (solo (up s (hval i)) (octaveTotal z.E q b)) (L.prox w Z) := by
  rw [volume_chord] at e
  have ex := (Loss.part_rsum (z.mute_channel s q b) (by legal) i).exposed.trans e
  rw [channel,ite_eq_left p] at ex
  exact v.solo (fine_total hq t h) ex w

theorem volume_chord_value (X) (hq) (u : ℝˢ)
    (h : ∀ i : Rung z.E, EmitAt z.E q b (hval i) →
      z.duet (up s (hval i)) (octaveTotal z.E q b) X =ₐ[gS.v]
        (octaveRate z.E q (hval i) / octaveTotal z.E q b) * u) :
    z.volume (chord s q hq) b X =ₐ[gS.v] u := by
  rw [volume_chord,Loss.rsum_apply (by legal)]
  have eq : hsum (fun i => (emittedRate z.E q b i / octaveTotal z.E q b) * u) = u := by
    have p := octaveTotal_ge z.E (show 0 ≤ q by trop) b
    calc
      _ = (hsum (emittedRate z.E q b) / octaveTotal z.E q b) * u := by focus_sum; intro; rfl
      _ = u := by
        change (octaveTotal z.E q b / _) * u = u
        rw [div_self (by trop),one_mul]
  rw [← eq]
  refine htune_sum (by trop) (by legal) (by legal) (fun i => ?_)
  rw [channel, emittedRate]
  split
  · apply h; assumption
  · rw [Loss.zero_apply,zero_div,zero_mul]; rtrop

theorem broadcast_chord [z.PitchEngine] (s q hq) (t : gS.Tiny q) :
    z.Broadcast (chord s q hq) := by
  intro b b' h h' c Z v L e w
  have p : 0 < q := by trop
  obtain ⟨d,ed,r⟩ := emit_reach z.E p b
  have chamber' (i) (hi : i ≤ hval d) :
      z.Resonates gS (solo (up s i) (octaveTotal z.E q b)) (L.prox w Z) := by
    obtain ⟨i,rfl⟩ : ∃ j : Rung z.E, i = hval j := by
      standardize with hi; exact ⟨⟨i,lt_of_le_of_lt hi d.isLt⟩,rfl⟩
    exact z.chamber v e t h w (emit_prefix p hi ed)
  obtain ⟨u,y⟩ := solo_calibrate (by standardize; exact Nat.le_of_lt_succ d.isLt) p chamber' r
  have price (a) (ha : Thin a)
      (m : octaveTotal z.E q b ≼ₐ[gS.v] octaveTotal z.E q a) :
      z.volume (chord s q hq) a (L.prox w Z) =ₐ[gS.v] u := by
    refine z.volume_chord_value _ _ _ (fun i hi => y _ (fine_total hq t ha) m _ ?_)
    trop only [p, le_octaveTotal z.E p.le hi]
  exact (price b' h' (spread_total hq h h' c)).trans (price b h (by trop)).symm

end Archive
end OAI.NumberTheory.RankCircuits
