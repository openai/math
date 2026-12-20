/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Charge
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open Arena Tally

variable {G : Scale} {A : Arena G}

structure Instrument (E : EC.Env) (V : A.Obj) where
  note : Note E → Loss V
  legal_note : Legal note
  /-- Explicit owe-letter. Used for executing long contraction iterations. -/
  jingle : Note E → V.Aut × G.R
  jingleL : Legal jingle
  jingles (i) : note i = Loss.owe (jingle i).1 (jingle i).2

namespace Instrument

variable {E : EC.Env} {V : A.Obj} (D : Instrument E V)

instance : Law (Instrument E V)
    ((internalSpace Dyn.{0}).hom ((Arena.Obj.Iso.space A A).prod (Space.witness (internalSpace Dyn.{0})))) :=
  Law.pull jingle

instance : AllLegal (Instrument E V) := ⟨fun d => d.jingleL⟩

@[legal] theorem legal_jingle : Legal (@jingle G A E V) := legal_fun fun _ _ h => h

@[legal] theorem legal_proj : Legal (@note G A E V) := by
  rw [show @note G A E V = fun d i => Loss.owe (d.jingle i).1 (d.jingle i).2
    from funext fun d => funext d.jingles]
  legal

def loss (μ : Mix G (Note E)) : Loss V := μ.loss D.note D.legal_note

@[legal] theorem legal_loss : Legal (@loss G A E V) := by unfold loss; legal

variable {b : ℝˢ}

def band (a : Audible G b) (s : Score E) := D.loss (s.atBand a)

@[legal] theorem legal_band : Legal (@band G A E V) := by unfold band; legal

variable (a : Audible G b)

@[simp] theorem band_zero : D.band a 0 = 0 :=
  Mix.loss_zero D.note D.legal_note

theorem band_add (s t) : D.band a (s+t) = D.band a s + D.band a t :=
  Mix.loss_add _ D.legal_note (s.atBand a) (t.atBand a)

theorem band_pedal (s : Score E) (c) (lc mc) :
    D.band a (s.pedal c lc mc) = G.res (c b) • D.band a s :=
  Mix.loss_scale _ D.legal_note _ (s.atBand a) (mc a)

theorem band_scale (c) (s : Score E) (mc) :
    D.band a (s.scale c mc) = G.res c • D.band a s :=
  Mix.loss_scale _ D.legal_note _ (s.atBand a) (mc.mono a.le)

theorem band_sum {I : NSA.Obj.{0}} [gS.Small I] [G.Small I]
    (s : I → Score E) (h) :
    D.band a (Score.sum s h) = Loss.rsum (fun i => D.band a (s i)) :=
  Mix.loss_sum _ D.legal_note (fun i => (s i).atBand a) (by legal)

theorem band_atom (i) : D.band a (.atom i) = D.note i := Mix.loss_atom _ D.legal_note i

theorem band_sum_apply {I : NSA.Obj.{0}} [gS.Small I] [G.Small I]
    (s : I → Score E) (h) (X : V.Pt) :
    D.band a (Score.sum s h) X = Scale.sum (fun i => D.band a (s i) X) := by
  rw [band_sum,Loss.rsum_apply (by legal)]

open Classical

theorem band_dual (u) :
    D.band a (dual u) =
      D.note (probeNote u (std false)) + D.note (probeNote u (std true)) := by
  rw [dual,band_add,band_atom,band_atom]

theorem band_partChord (u q i) :
    D.band a (partChord u q i) =
      if EmitAt E q b (hval i) then D.band a (dual (octave E (hval i) • u))
      else 0 := by
  rw [partChord,band_pedal]; split
  · ext; rw [Loss.smul_apply,Scale.res_one,max_eq_left (by cash),one_mul]
  · ext; rw [Loss.smul_apply,Scale.res_zero,max_self,zero_mul,Loss.zero_apply]

theorem band_chord [G.Small (Rung E)] (u q hq) :
    D.band a (chord u q hq) =
      G.res ((4 * octaveTotal E q b)⁻¹) •
        Loss.rsum (fun i => D.band a (partChord u q i)) := by
  rw [chord,band_pedal,band_sum]

theorem band_chord_apply [G.Small (Rung E)] (u q hq) (X) :
    D.band a (chord u q hq) X =
      G.res ((4 * octaveTotal E q b)⁻¹) *
        Scale.sum (fun i => D.band a (partChord u q i) X) := by
  have : 0 ≤ G.res ((4 * octaveTotal E q b)⁻¹) := by
    rtrop [volume_mod hq a, octaveTotal_ge E (show 0 ≤ q by trop) b]
  rw [band_chord,Loss.smul_apply,max_eq_left this,Loss.rsum_apply (by legal)]

theorem band_pen [G.Small Col] [G.Small Check] (r) :
    D.band a (pen E r) =
      G.res (Q 1100) • Loss.rsum (fun i => Loss.rsum
        (fun j => D.note (tiltNote (peg E r i) j))) := by
  simp only [pen,band_scale,band_sum,band_atom]

variable {A : Arena topS} {V : A.Obj} (D : Instrument E V)

/-- Scored charge (dense, at Top). -/
abbrev dense := D.band (topAudible 0)

theorem dense_chord (u q hq) (qp : Literal E q) :
    D.dense (chord u q hq) =
      topS.res ((4 * q)⁻¹) • D.dense (dual u) := by
  rw [dense, band_chord, octaveTotal_dense E qp]
  congr 1
  convert Loss.rsum_spike (rungZero E) (D.dense (dual u)) using 1
  congr 1
  funext i
  rw [band_partChord,qp.emit,
    show hval i = 0 ↔ rungZero E = i by standardize; rw [Fin.ext_iff,eq_comm]]
  split
  · subst i
    rw [val_rungZero,octave_zero,show (1:ℕˢ) • u = u by standardize; simp]
  · rfl

end Instrument
end OAI.NumberTheory.RankCircuits.Harp
