/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Reef
public import OAI.NumberTheory.RankCircuits.Freeze.Plain
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove
public import OAI.NumberTheory.RankCircuits.Flags.VolView

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

/-- Main cold slot arena at a given precision, normalized by volume. -/
abbrev wharfAt (z : Archive) (s : Slot) (l : g ≤ Camp.main.G) :=
  (z.main.X s).volView g l

/-- Finest precision. -/
abbrev wharf (z : Archive) (s : Slot) := wharfAt z s le_rfl

@[legal] theorem legal_wharfAt : Legal (wharfAt (g := g) z) := by
  unfold wharfAt; legal

@[legal] theorem legal_wharf : Legal (wharf z) := by unfold wharf; legal


namespace Torch

/-- Action on slot arena. -/
abbrev dock (T : Torch z) (s : Slot) (l : g ≤ Camp.main.G) (u : Swarm z) :=
  (wharfAt z s l).act (T.cold s u)

@[legal] theorem legal_dock (T : Torch z) : Legal (T.dock (g := g)) := by
  unfold dock; legal

variable [PlaceAPI] (T : Torch z) (hs : z.main.Live s)

def reefAt (T : Torch z) (hs : z.main.Live s) (l : g ≤ Camp.main.G) :
    Reef z.E (wharfAt z s l) where
  act u := T.dock s l (plain z u)
  thru u X Y := X.leak (z.main.ver s (T.emit u)) Y
  legal := by legal
  one := by rw [dock,plain_one,T.cold_one hs, Arena.Obj.act_one]
  mul hu hv := by rw [dock,T.cold_plain_mul hs hu hv,Arena.Obj.act_mul]
  cost hu X Y := by
    dsimp only
    rw [← T.cold_plain_hom hs hu]
    exact Arena.Obj.leak_eq_owe _ rfl X Y
  zero X Y := by dsimp only; rw [T.emit_zero,z.main.ver_zero hs,X.leak_zero]
  sum hu hv X Y := by
    dsimp only
    rw [T.emit_add,z.main.ver_add hs (T.thin_cheap hu) (T.thin_cheap hv)]
    exact X.leak_add ..
  comp hu hv X Y Z := by
    dsimp only
    rw [T.emit_mul,z.main.ver_mul hs (T.thin_cheap hu) (T.thin_cheap hv)]
    exact X.leak_comp _ Y _ Z

abbrev reef (T : Torch z) (hs : z.main.Live s) :
    Reef z.E (wharf z s) := T.reefAt hs le_rfl

theorem reefAt_act (l : g ≤ Camp.main.G) (u) :
    (T.reefAt hs l).act u = T.dock s l (plain z u) := rfl

theorem reef_act (u) :
    (T.reef hs).act u = T.dock s le_rfl (plain z u) := rfl

theorem reefAt_calm (l : g ≤ Camp.main.G) (X : (wharfAt z s l).Pt) (δ : g.R) :
    (T.reefAt hs l).Calm X δ ↔
      ∀ a, Light a → X.leak (z.main.ver s (z.main.scalar a)) X ≤ δ := by
  simp only [Reef.Calm,reefAt,emit_foam]

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
