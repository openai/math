/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Bay
public import OAI.NumberTheory.RankCircuits.Dynamo.Chain
public import OAI.NumberTheory.RankCircuits.Hearth.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

local instance : Nonempty Site := ⟨inlet⟩

variable {p : Permit} {e : Template} {r : ℝˢ} {f : Fuel}

theorem reach_run (X : V.Pt) (h : e.Good) (d : Damp r) (b : Warm f)
    (m : ∀ i, f.Uses i → i ∈ p.rows) (v : Site) :
    Reach (D.Play p) X netCap (D.run e r f X v) := by
  by_cases t : e.On v
  swap
  · rw [D.run_off r f X t]
    exact (Reach.self _ _).mono (by trop)
  rw [← atFoot (h.mem t)]
  refine reach_absorb (fun i : Foot => D.run e r f X (ival i)) (fun i => e.barrier (ival i))
    (by legal) (by legal) (fun _ => h.barrier_bounds _) ?_ _
  intro i
  by_cases t : e.On (ival i)
  · right; left
    refine ⟨e.dist r (ival i),fun p => foot (e.wire (ival i) p),?_⟩
    simp only [h.foot_wire t]
    exact ⟨⟨_,h.allows d t b m,D.run_on f X h d t⟩,h.barrier_step t d⟩
  left
  rw [D.run_off r f X t]
  exact (Reach.self _ _).mono (h.barrier_bounds _).1

theorem trail_run (X : V.Pt) (h : e.Good) (d : Damp r) (b : Warm f)
    (m : ∀ i, f.Uses i → i ∈ p.rows) (v : Site) :
    D.Trail p X (D.run e r f X v) :=
  ⟨_,by trop,D.reach_run X h d b m v⟩

theorem trail_stage (X : V.Pt) (b : Centered f)
    (m : ∀ i, f.Uses i → i ∈ p.rows) : D.Trail p X (D.stage f X) :=
  D.trail_run X Zoom.final_good damp_zero b.warm m _

variable {D} {S X : V.Pt}

theorem Trail.charged_run (tX : D.Trail p S X)
    (h : e.Good) (d : Damp r) (b : Warm f) (m : ∀ i, f.Uses i → i ∈ p.rows)
    {v} (t : e.On v) :
    D.Charged p S (e.tag r f v) (e.dist r v)
      (fun i => D.run e r f X (e.wire v i)) (D.run e r f X v) :=
  ⟨h.allows d t b m, fun _ => tX.trans (D.trail_run _ h d b m _), D.run_on f X h d t⟩

theorem Trail.fired_pulse (tX : D.Trail p S X)
    {j u i} (a : p.Allows (.pulse j u i)) :
    D.Fired p S (.pulse j u i) (D.pulse j u i X) :=
  ⟨.unary,fun _ => X,a,fun _ => tX,rfl⟩

end OAI.NumberTheory.RankCircuits.Harp.Instrument

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Hearth Template

theorem final_mode : final.mode final.terminal = .arc := by
  unfold final; standardize; rfl

theorem final_offset : final.offset final.terminal = 0 := by
  have : final.offset final.terminal = off 1 1 := by
    unfold final; standardize; rfl
  rw [this]; simp [off]

theorem final_power : final.power final.terminal = spring := by
  rw [power,final_mode,ite_eq_right,ite_eq_right] <;> standardize <;> simp

theorem final_tag (f) : final.tag 0 f final.terminal = .burn f spring := by
  rw [tag,final_mode,ite_eq_right,final_good.scale_zero final_good.terminal_on,final_power,
    fuel,final_offset,Fuel.shift_zero]
  standardize; simp

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)
variable {D} {p : Permit} {S X : V.Pt} {f : Fuel}

theorem Trail.fired_stage (tX : D.Trail p S X)
    (b : Centered f) (m : ∀ i, f.Uses i → i ∈ p.rows) :
    D.Fired p S (.burn f spring) (D.stage f X) := by
  rw [← Zoom.final_tag]
  exact (tX.charged_run Zoom.final_good damp_zero b.warm m Zoom.final_good.terminal_on).fired

end OAI.NumberTheory.RankCircuits.Harp.Instrument
