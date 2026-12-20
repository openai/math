/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Harp.Mouthpiece
public import OAI.NumberTheory.RankCircuits.Harp.Register
public import OAI.NumberTheory.RankCircuits.Flags.Near

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Igneous Growth ScaleSeq Square
open Harp Arena Dynamo

variable {z : Archive} [z.Ukulele]
variable {X : z.Z.Pt} {r : Row} {t : ℝˢ}

private theorem axis_piece (mild : gS.Mod (z.harp.dense (j z.E r t) X).val) (i : Col) :
    gS.Mod (z.harp.dense (stem z.E r t (Stencil.axis i)) X).val := by
  rw [Instrument.dense,j, Instrument.band_scale,Instrument.band_add,
    Instrument.band_scale,Loss.smul_apply,Loss.add_apply,
    Loss.smul_apply,max_eq_left (by rtrop),max_eq_left (by rtrop)] at mild
  have bank_mod : gS.Mod (z.harp.dense (bank z.E r t) X).val := by rtrop only [mild]
  clear mild
  rw [Instrument.dense,bank,Instrument.band_sum_apply] at bank_mod
  rtrop only [bank_mod, Scale.single_le_sum (f:=fun i => z.harp.dense
    (stem z.E r t (Stencil.axis i)) X) (by legal) (fun _ => by rtrop) i]

/-- Moderate trace price suffices here; gives moderate basic charges
and thus payment for a dew-free voucher (`static_erosion`)
on the axis. -/
theorem tiny_noise_of_voucher [z.RichHarp] (gentle : z.Gentle X) (fits : X.Fits gS) (clock : |t| ≤ clockCap)
    (mild : gS.Mod (z.harp.dense (j z.E r t) X).val)
    {i : Col} {u} {k : ℕˢ} (hk : gS.Tiny (k * price z.E r t i))
    (v : Voucher (tileColor z.E) (peg z.E r i) 0 k 0 0 0 u)
    (vivid : Vivid u) :
    gS.Tiny (z.noise u X X).val := by
  have h := axis_piece mild i
  rw [z.dense_stem _ clock (Stencil.axis_sized i),
    Stencil.axis_rate,Stencil.axis_rod,Archive.duet,Loss.smul_apply,Loss.add_apply] at h
  have p : z.PaidTap X (peg z.E r i) (price z.E r t i) := by
    refine ⟨?_,fun b => ?_⟩
    · rw [← Stencil.axis_rate]
      exact fine_rate zone_gS clock (Stencil.axis_sized i)
    · cases b <;> rtrop only [h]
  have t := static_erosion gentle fits p v vivid (by trop)
  rtrop only [hk,p.price,t]

theorem near_sound_of_tiny_noise {u} (v : Vivid u)
    (f : X.Fits gS) (h : gS.Tiny (z.noise u X X).val) :
    X.Near gS (z.sound u X) := by
  rw [z.noise_sound v] at h
  obtain ⟨b,m,p⟩ := f
  have d := p.d_sq_le (((z.sound u).box X b).mpr p)
  rw [Pt.d₁] at d
  have e := X.owe_neg (z.sound u X) 0
  rw [neg_zero,(z.sound u).tr] at e
  rtrop

end Archive
end OAI.NumberTheory.RankCircuits
