module

public import OAI.NumberTheory.ShaFiniteness.Via.Theory
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Frame
import OAI.NumberTheory.ShaFiniteness.FS.Width
import OAI.NumberTheory.ShaFiniteness.FS.Send
import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg

/-!
## Passing to degree relaxation
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {I : Type} {s : ScoreScale I}
variable {A : I → Cabinet D} {M : Menu}

theorem Plate.deg_mono_width
    {W : WC D.wt} [W.Sound] {t : Stamp} (B : Plate D W t)
    {w w'} (h : w ≤ w') (X) : (B.can w).deg X ≤ (B.can w').deg X :=
  ((B.integral_id h).map_inj (fun _ _ h => h) X).trans_eq
    (congrArg _ (Obj.Hom.id_map X))

namespace ScoreScale.FitsCabinet

variable (f : s.FitsCabinet A M)

abbrev atI (t : M) (i : I) := requestAt f.sub t i

abbrev slot (t : M) (i : I) : Plate D (A i).W t.val := (A i).slot (f.atI t i)

include f

theorem surj_ge (t : M) (w) :
    ∃ w' ≥ w, ∀ᶠ i in s.filter, Function.Surjective ((A i).ev (f.atI t i) w') := by
  obtain ⟨u,hu⟩ := f.surj t
  exact ⟨max w u, le_max_left ..,
    hu.mono fun i => (A i).ev_surjective_mono _ (le_max_right ..)⟩

theorem reads_mass (t : M) {r} (h : s.Reads (fun i => (A i).ordinary (f.atI t i)) r) (w) :
    s.Reads (fun i => ((f.slot t i).can w).mass)
      (r + (w - t.val.width) * (t.val.rate * t.val.width)) :=
  (h.add (((f.reads_slot t).const_mul _).const_mul _)).congr fun i =>
    ((f.slot t i).mass_width ..).symm

theorem fits_slot (t : M) (w) : s.FitsBundle (fun i => (f.slot t i).can w) where
  vol := (f.reads_slot t).bound
  mass := (f.reads_mass t (f.fee_bound t).reads w).bound
  upper := by
    obtain ⟨w',hw',surj⟩ := f.surj_ge t w
    exact ⟨_, (f.reads_mass t (f.fee_bound t).reads w').bound, surj.mono fun i hi X =>
      ((f.slot t i).deg_mono_width hw' X).trans ((A i).deg_le_mass _ w' hi X)⟩

theorem fits_V (w) : s.FitsBundle (fun i => (A i).V w) where
  vol := (f.reads_V w).bound
  mass := s.bound_zero.congr fun i => ((A i).neutral w).mass.symm
  upper := ⟨_, s.bound_zero, .of_forall fun i X => ((A i).neutral w).le X⟩

end ScoreScale.FitsCabinet

end OAI.NumberTheory.ShaFiniteness
