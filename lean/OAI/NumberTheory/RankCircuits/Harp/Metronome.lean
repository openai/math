/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Tempo

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq EC Igneous

namespace Harp

open ScaleSeq Stencil

theorem profile_entry_clock {E : Env} {r : Row} (t σ : ℝˢ)
    {s} (hs : Sized s) (b i) :
    (register E r t).factor (rate s E r σ) i * vec s b i =
      hsqrt (hexp (t-σ)) * weight s b i := by
  have e : rowPrice E r t = hexp (t-σ) * rowPrice E r σ := by
    unfold rowPrice rowRate
    rw [show hexp t = hexp (t-σ) * hexp σ by
      standardize; rw [← Real.exp_add,sub_add_cancel]]
    ring
  rw [← profile_weight (t:=σ) (E:=E) (r:=r) hs,profile_entry,
    register_factor,register_factor,e]
  rw [show hsqrt (hexp (t-σ) * rowPrice E r σ) =
      hsqrt (hexp (t-σ)) * hsqrt (rowPrice E r σ) by
        standardize; exact Real.sqrt_mul (Real.exp_pos _).le _]
  ring

end Harp

namespace Archive.Recital

open Tally Arena Harp Harp.Stencil

set_option synthInstance.maxSize 4096

variable {z : Archive} [z.Ukulele] [z.PitchEngine] {r : Row} {t σ : ℝˢ} {Y : z.Z.Pt}
  (h : z.Recital gS r t Y)

include h

theorem stem_clock (p : |σ| ≤ clockCap) (a : gS.Mod (hexp (t-σ))) {s} (hs : Sound gS s) :
    (z.harp.dense (stem z.E r σ s) Y).val =ₐ[gS.v]
      hexp (t-σ) * (z.harp.dense (stem z.E r t s) Y).val := by
  have md (b i) :
      gS.Mod ((register z.E r t).factor (rate s z.E r σ) i * vec s b i) := by
    rw [profile_entry_clock _ _ hs.sized]
    trop only [a,hs.mod b, entry_le_hvnorm (weight s b) i]
  rw [z.dense_stem _ p hs.sized,Stencil.rod,← register_rod (t:=t)]
  refine (h.toResonates.costs_duet _ (fine_rate h.zone p hs.sized) md).eq
    ((h.costs_stem hs).scale _ a) (fun b i j => ?_)
  rw [profile_entry_clock _ _ hs.sized,profile_entry_clock _ _ hs.sized]
  have e : hsqrt (hexp (t-σ)) ^ 2 = hexp (t-σ) := by
    standardize; exact Real.sq_sqrt (Real.exp_pos _).le
  have f (x y) : hsqrt (hexp (t-σ)) * x * (hsqrt (hexp (t-σ)) * y) =
      hexp (t-σ) * (x * y) := by
    linear_combination x*y*e
  rw [f]; trop

omit h in
private theorem heat_join {x y u v : ℝˢ} (a : x =ₐ[gS.v] hexp (t-σ) * y)
    (b : u =ₐ[gS.v] hexp (t-σ) * v)
    {c d : ℝˢ} (mc : gS.Mod c) (md : gS.Mod d) :
    c * (d*x + u) =ₐ[gS.v] hexp (t-σ) * (c * (d*y + v)) := by
  rw [show hexp (t-σ) * (c * (d*y + v)) =
    c * (d * (hexp (t-σ)*y) + hexp (t-σ)*v) by ring]
  xtrop only [a,b,mc,md]

omit h in
private theorem res_coeff {c : ℝˢ} (mc : gS.Mod c) {x y : topS.R} :
    (x.val =ₐ[gS.v] c * y.val) ↔ (x.val =ₐ[gS.v] (topS.res c).val * y.val) := by
  have a : (topS.res c).val =ₐ[topS.v] c := by rtrop
  have b : (topS.res c).val * y.val =ₐ[topS.v] c * y.val := by
    xrtrop only [a]
  constructor <;> intro u <;> rtrop only [u,b]

theorem timed : z.harp.Timed r t Y := by
  refine ⟨?_,fun mx p a => h.stem_clock p a (physical_sound h.zone mx)⟩
  intro σ p a
  simp only [j,bank,Instrument.dense,Instrument.band_scale,Instrument.band_add,
    Loss.smul_apply,Loss.add_apply,Instrument.band_sum_apply,Scale.R.val_mul,Scale.R.val_add]
  refine heat_join ?_ ?_ (by rtrop) (by rtrop)
  · rw [res_coeff a]
    vfocus_sum
    intro i
    rw [Scale.R.val_mul, ← res_coeff a]
    exact h.stem_clock p a (axis_sound _ i)
  · rw [res_coeff a]
    vfocus_sum
    intro i
    rw [Scale.R.val_mul, ← res_coeff a]
    exact h.stem_clock p a (extra_sound h.zone i)

end Archive.Recital

end OAI.NumberTheory.RankCircuits
