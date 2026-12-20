module

public import OAI.NumberTheory.ShaFiniteness.Via.Square
import OAI.NumberTheory.ShaFiniteness.FS.Width
import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Scores

/-!
# Semicontinuity for the ordinary fee, with normalization bias

Bias is the score that can be concentrated on lifts of zero. It only
grows with increasing width. At sufficiently large width all source
subdegrees are bounded by mass; hence target mass plus bias is bounded
by the score of source mass. Since mass has the same linear variation
in width on both sides, the inequality holds for all widths.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace WCPortal

variable {I : Type} {D : Script} {s : ScoreScale I} {A : I → Cabinet D} {M : Menu}
variable {R : WC D.wt} [R.Sound]

namespace Receive

variable {P : WCPortal s (fun i => (A i).W) R} {f : s.FitsCabinet A M}
variable (L : P.Receive f)

theorem bias_mono (t : M) {w w'} (h : w ≤ w') :
    ((L.slot t).pass w).bias ≤ ((L.slot t).pass w').bias := by
  let q := (L.slot t).pass w'
  obtain ⟨X,cut,hx⟩ := ((L.slot t).pass w).relax.attain (t := 0) (Bundle.deg_bot _)
  rw [zero_add] at hx
  have cmp (i) := (f.slot t i).deg_mono_width h (X i)
  obtain ⟨r,hr⟩ := BundleFam.exists_scores
    (A := fun i => (f.slot t i).can w') (X := X) q.fits hx.2.bound
    (hx.1.mono fun i hi => hi.price.symm.trans_le (cmp i))
  refine le_trans (hx.le hr.2 (hr.1.mono fun i hi => (cmp i).trans_eq hi.price)) ?_
  have e := q.relax.lower ⟨X,cut,hr⟩
  rw [Bundle.deg_bot] at e
  exact sub_nonpos.mp (WithBot.coe_le_coe.mp e)

abbrev toll (t : M) : ℝ := ((L.slot t).pass t.val.width).bias

theorem ordinary_le (t : M) {r} (h : s.Reads (fun i => (A i).ordinary (f.atI t i)) r) :
    L.square.ordinary t + L.toll t ≤ r := by
  obtain ⟨w,hw,surj⟩ := f.surj_ge t t.val.width
  apply le_trans (add_le_add le_rfl (L.bias_mono t hw))
  apply le_of_add_le_add_right (a := (w - t.val.width) * (L.square.slot t).capacity)
  unfold Cabinet.ordinary
  erw [add_right_comm, ← Plate.mass_width, Plate.capacity, L.square.slot_vol]
  exact ((L.slot t).pass w).mass_le (f.reads_mass t h w)
    (surj.mono fun i => (A i).deg_le_mass _ w)

end Receive
end WCPortal

end OAI.NumberTheory.ShaFiniteness
