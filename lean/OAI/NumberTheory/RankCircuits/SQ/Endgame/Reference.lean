/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.WFlags.Rich
public import OAI.NumberTheory.RankCircuits.Rich.Stock
public import OAI.NumberTheory.RankCircuits.Rich.Plots

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Targets
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Recoil
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)


/-- Reference grid. -/
def rangeRail : Rail z.G (10*t.m.v) t.η :=
  Rail.make (by simpa using t.mark_ofNat 10) t.fine.1 (by xtrop) (by xtrop) (by xtrop)

theorem ladder_finite (i : I) : t.m.Mod (hnceil (100*t.m.v / t.r i)) := by
  xtrop +cash

/-- Half-radius ladder, covering the full reference range. -/
def ladder (i : I) : Recoil.Ladder z.G where
  h := z.G.res (t.r i) / 2
  n := hnceil (100*t.m.v / t.r i)
  nn := by xrtrop
  finite := (t.ladder_finite i).mono (by xtrop)

theorem ladder_n (i) : t.m.Mod (t.ladder i).n := by
  exact t.ladder_finite i

theorem ladder_h (i) : z.G.res (t.r i) = 2*(t.ladder i).h := by
  simp only [ladder]; ring

theorem ladder_cap (i) :
    z.G.res (10*t.m.v) + z.G.res t.m.v ≤ (t.ladder i).cap := by
  simp only [Recoil.Ladder.cap,ladder]
  xrtrop +cash

/-- Objective, in residue for minimization. -/
def objective (i) (F : t.Flag i) :=
  k.energy (t.s i) F + z.G.res t.lam * F.nd (t.x i) ^ 2 / 2 +
    z.G.res t.b * (t.ladder i).penalty F (t.y i)

@[legal] theorem legal_objective (i) : Legal (t.objective i) := by unfold objective; legal

def toll (i) (F : t.Flag i) := ((t.ladder i).penalty F (t.y i)).val

theorem toll_pos (i F) : 0 ≤ t.toll i F := by
  unfold toll; xrtrop only [(t.ladder i).positive F (t.y i)]

theorem toll_size (i) {F : t.Flag i} (f : F.Fits t.m) : t.m.Mod (t.toll i F) := by
  have lo := t.toll_pos i F
  unfold toll at *
  xrtrop only [lo,(t.ladder i).upper F (t.y i),f.nd (t.y_fits i),t.ladder_n i]

theorem objective_eq (i F) :
    (t.objective i F).val =ₐ[t.m.v]
    price k t.lam (t.s i) (t.x i) F + t.b * t.toll i F := by
  unfold objective price toll
  -- Inputs may be large, but residue-field inputs tame in z.G.
  xrtrop +cash

/-- Any exact minimizer works as reference. -/
structure Reference (i) (R : t.Flag i) : Prop where
  grid : R.On t.rangeRail.grid
  minimizes (F : t.Flag i) : F.On t.rangeRail.grid → t.objective i R ≤ t.objective i F

attribute [local rich_unfold] Flag.nd Flag.unitPt energy

theorem reference (i) : ∃ R, t.Reference i R := by
  obtain ⟨x,_,g,h⟩ := Flag.min_on_stock (fun _ : fixed Unit => z.X (t.s i))
    (fun _ => t.rangeRail.grid) (fun _ => t.objective i) (hf := by
      unfold objective Recoil.Ladder.penalty Recoil.Ladder.toll Recoil.Ladder.total
      have : 0 ≤ z.G.res (t.s i).mu := by xrtrop
      rich)
  exact ⟨x (std ()),g (std ()),h (std ())⟩

theorem zero_feasible (i) : (0 : t.Flag i).On t.rangeRail.grid := by
  apply t.rangeRail.on
  · constructor
    · intro x h; rw [Flag.cut_zero,ite_eq_left]; xtrop
    · intro x h; rw [Flag.cut_zero,ite_eq_right]; xtrop
  · intro x y h; simp only [Flag.cut_zero,h 0 mark_zero]

theorem price_size (i) {F : t.Flag i} (f : F.Fits t.m) :
    t.m.Mod (price k t.lam (t.s i) (t.x i) F - (k.energy (t.s i) F).val) := by
  unfold price; xtrop only [f.nd (t.x_fits i)]

theorem price_zero (i) : t.m.Mod (price k t.lam (t.s i) (t.x i) 0) := by
  have f : (0 : t.Flag i).Fits t.m := by simp
  have e : k.energy (t.s i) 0 = 0 := by rw [energy,Bundle.dg_zero,neg_zero,zero_div]
  xrtrop only [t.price_size i f,e]

namespace Reference
variable {t} {i : I} {R : t.Flag i} (h : t.Reference i R)
include h

theorem box : R.box (10*t.m.v) := t.rangeRail.box h.grid

theorem fits : R.Fits t.m := ⟨_,by xtrop,h.box⟩

theorem compare (F) (g : F.On t.rangeRail.grid) :
    price k t.lam (t.s i) (t.x i) R + t.b * t.toll i R ≤ₐ[t.m.v]
    price k t.lam (t.s i) (t.x i) F + t.b * t.toll i F := by
  xrtrop only [h.minimizes F g,t.objective_eq i R,t.objective_eq i F]

variable [Soundness]

theorem cost : t.m.Mod (k.energy (t.s i) R).val := by
  have f : (0 : t.Flag i).Fits t.m := by simp
  xtrop only [h.compare 0 (t.zero_feasible i),t.toll_pos i R,t.toll_size i f,t.price_zero i,
    t.price_size i h.fits,k.energy_lower (by xtrop) (t.good_m i) h.fits]

theorem price_mod : t.m.Mod (price k t.lam (t.s i) (t.x i) R) := by
  xtrop only [h.cost,t.price_size i h.fits]

theorem target : t.Target i R :=
  ⟨t.rangeRail.rebox _ h.grid (h.box.mono (show 10*t.m.v ≤ 12*t.m.v by xtrop +cash)),h.cost⟩

end Reference

def References (R : t.Flags) := ∀ i, t.Reference i (R i)

theorem references : ∃ R, t.References R := Classical.axiom_of_choice t.reference

/-- Test on arbitrary flags. -/
def Tests (T R : t.Flags) := ∀ i, (T i).Nudged (R i) (t.d i / 3)

/-- Roomier test condition after rounding. -/
def Checks (T R : t.Flags) := ∀ i, (T i).Nudged (R i) (t.r i / 2)

/-- Sum of gains at tests. -/
def net (T R : t.Flags) := ∑ i, t.gain i (T i) (R i)

theorem checks_self (R) : t.Checks R R := fun _ => (Flag.Nudged.refl _).mono (by xtrop)

theorem net_self (R) : t.net R R = 0 := by simp [net,gain]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
