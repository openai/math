/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Wharf
public import OAI.NumberTheory.RankCircuits.Freeze.Quartz
public import OAI.NumberTheory.RankCircuits.Freeze.Refract
public import OAI.NumberTheory.RankCircuits.Flags.Refine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

/-- The drop from finest wharf to precision g. -/
abbrev skim (z : Archive) (s : Slot) (l : g ≤ Camp.main.G) :
    (wharf z s).Drop (wharfAt z s l) :=
  (wharfAt z s l).drop ⟨l,le_rfl⟩


namespace Torch

variable (T : Torch z)

@[trop_unfold] def toll (g : Scale) : g.R := g.res ((2*T.eta)⁻¹)

def tideAt (s : Slot) (l : g ≤ Camp.main.G) (u : Wave z.E) : Loss (wharfAt z s l) :=
  T.toll g • Loss.owe (T.dock s l (plain z u)) 0

/-- Normalized leakage. (Swarm action at finest wharf.) -/
abbrev tide (s : Slot) (u : Wave z.E) : Loss (wharf z s) := T.tideAt s le_rfl u

@[legal] theorem legal_tideAt : Legal (T.tideAt (g := g)) := by unfold tideAt; legal
@[legal] theorem legal_tide : Legal T.tide := by unfold tide; legal

theorem tideAt_eq [PlaceAPI] (hs : z.main.Live s) (l : g ≤ Camp.main.G) (u) :
    T.tideAt s l u = (T.reefAt hs l).loss (T.toll g) u := rfl

theorem tide_apply (s) (u) (X : (wharf z s).Pt) :
    T.tide s u X = T.toll Camp.main.G *
      (T.dock s le_rfl (plain z u) X).owe X 0 := by
  rw [tide,tideAt,Loss.smul_apply,max_eq_left (by rtrop),Loss.owe_apply,min_self]

theorem skim_dock (l : g ≤ Camp.main.G) {X : (wharf z s).Pt} (hx : X.Fits g) (u) :
    skim z s l (T.dock s le_rfl u X) = T.dock s l u (skim z s l X) :=
  (wharfAt z s l).drop_act ⟨l,le_rfl⟩ hx _

theorem skim_tide (p : gS ≤ g) (l : g ≤ Camp.main.G)
    {X : (wharf z s).Pt} (hx : X.Fits g) (u) :
    Tracks (T.tide s u X) (T.tideAt s l u (skim z s l X)) := by
  rw [T.tide_apply,tideAt,Loss.smul_apply,max_eq_left (by rtrop),
    Loss.owe_apply,min_self, ← T.skim_dock l hx]
  refine Mine.tracks_mul (by rtrop) ((skim z s l).owe_zero ?_ hx)
  obtain ⟨a,h,f⟩ := hx
  exact ⟨a,h,(Arena.Obj.Iso.box ..).mpr f⟩

theorem tide_calibrated (p : gS ≤ g) (l : g ≤ Camp.main.G)
    {n : Type} [Fintype n] {Y : Panel n → (wharf z s).Pt}
    (fits : ∀ P, (Y P).Fits g) {x u}
    (c : Calibrated (fun P => skim z s l (Y P)) x (T.tideAt s l u)) :
    Calibrated Y x (T.tide s u) :=
  Mine.calibrated_pull _ (by trop) l fits (fun _ f => T.skim_tide p l f _) c

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
