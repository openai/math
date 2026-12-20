module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Harp.Sound
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Build

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open MW

namespace Igneous.Rack
open Spectral Classical

variable {E : EC.Env} (r : Rack) (j : EC.Job E)
  (S I U : Type)

def listenShift :
    Shift (r.Registry j) (S × (r.Actor j × I) × U) r.Tile where
  go x i := (i.1, ((r.strum j).go x i.2.1.1, i.2.1.2), i.2.2)
  color i := (r.strum j).color i.2.1.1
  zero _ := by simp only [Shift.zero, Prod.mk.eta]
  add _ _ _ := by rw [Shift.add]
  inv _ _ := (r.strum j).inv _ _

variable [Fintype (S × (r.Actor j × I) × U)] [DecidableEq (S × (r.Actor j × I) × U)]

def listenSpec : Spectrum j.K (S × (r.Actor j × I) × U) (r.ToneSpace j) :=
  (r.listenShift j S I U).spec (r.pitch_perfect j)

theorem listenSpec_den :
    (r.listenSpec j S I U).den = Nat.card (r.Registry j) :=
  Nat.card_eq_fintype_card.symm

theorem listenSpec_mat (u) :
    (r.listenSpec j S I U).mat u =
      Pas.bundle (fun _ : S => Pas.strand U (Pas.strand I (Rack.play u))) := by
  ext1 ⟨a,⟨b,c⟩,d⟩ ⟨e,⟨f,g⟩,n⟩
  change (r.listenShift j S I U).mat (r.pitch j) u _ _ = _
  rw [Shift.row, Pas.bundle_apply]
  by_cases h : a = e <;> by_cases k : c = g <;> by_cases l : d = n <;>
    simp [l,h,k,listenShift,Pas.strand_apply,play_eq,Shift.row]
  congr! 7

end Igneous.Rack

namespace Harp
variable (E : EC.Env) (S I U : Obj.{0}) [s : HFinite S] [i : HFinite I] [v : HFinite U]

@[internal] def listenSpec :
    Cabinet.Rack (field E) (S ×ᵢ (Actor E ×ᵢ I) ×ᵢ U) (ToneSpace E) :=
  ★[r := rack, j := job E](letI := s; letI := i; letI := v;
    @Rack.listenSpec E r j S I U (Fintype.ofFinite _) (Classical.typeDecidableEq _))

theorem listenSpec_den :
    Cabinet.den (listenSpec E S I U) = hcard (Registry E) := by
  standardize with s i v
  exact @Rack.listenSpec_den _ _ _ _ _ _ (Fintype.ofFinite _) (Classical.typeDecidableEq _)

theorem listenSpec_mat (u) :
    Cabinet.matrix (listenSpec E S I U) u =
      (field E).ditto S ((field E).strand U ((field E).strand I (play u))) := by
  standardize with s i v
  exact @Rack.listenSpec_mat _ _ _ _ _ _ (Fintype.ofFinite _) (Classical.typeDecidableEq _) _

end Harp

namespace Archive

open Harp
variable (z : Archive)

open ScaleSeq

abbrev harpCab : Cabinet :=
  z.mwBooth (ToneSpace z.E)
    (listenSpec z.E z.Spect (Leaf.EPR z.E) (Pack z.E))
    (by
      obtain ⟨lo,hi⟩ := tone_card z.E
      have b : 0 ≤ hlog (hcard (ToneSpace z.E)) ∧
          hlog (hcard (ToneSpace z.E)) ≤ hlog (Cloud 680000000) := by
        standardize with lo hi
        exact ⟨Real.log_nonneg lo,Real.log_le_log (by linarith) hi⟩
      trop) (by
      rw [listenSpec_den]
      change Camp.main.G.Tiny (pitchRange z.E / _); trop)

theorem harpCab_mat (u) :
    z.harpCab.mat u = z.mainLift (awaken z.E (play u)) :=
  listenSpec_mat ..

end Archive
end OAI.NumberTheory.RankCircuits
