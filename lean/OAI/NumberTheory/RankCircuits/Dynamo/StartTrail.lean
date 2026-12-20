module
public import OAI.NumberTheory.RankCircuits.Dynamo.RunTrail

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

variable (S : V.Pt) {p : Permit}

private theorem reach_single (r x) (m : r ∈ p.rows) :
    Reach (D.Play p) S netCap (D.single r x S) :=
  D.reach_run S Zoom.final_good damp_zero
    ((centered_one ..).mpr x.time_le).warm (by simpa) _

private theorem reach_duoseg (r y) (m : r ∈ p.rows) :
    Reach (D.Play p) S (netCap+1) (D.duoseg r y S) := by
  apply Reach.gate (u:=fun i => D.single r (triple y.a y.b y.a i) S)
    (w:=.two y.ratio y.ratio_bounds) (fun _ => D.reach_single S _ _ m)
  refine ⟨.idle,p.allows_idle,?_⟩
  rw [cost_idle,Loss.zero_two]
  rfl

theorem reach_advance (i : Marker) (c : Cmd) (m : c.row ∈ p.rows)
    (k : c.Pulse → i ∉ pool p.retire) :
    Reach (D.Play p) S (netCap+1) (D.advance i c S) := by
  unfold advance
  split
  · rename_i t
    have b := (centered_one c.row _).mpr c.time_le
    refine Reach.gate (w:=.unary) (u:=fun _ => D.stage (.one c.row c.time) S)
      (fun _ => D.reach_run S Zoom.final_good damp_zero b.warm (by simpa) _) ?_
    exact ⟨.pulse c.row c.time i,(Permit.allows_pulse ..).mpr
      ⟨by trop [c.time_le],m,k t⟩,rfl⟩
  exact D.reach_duoseg S _ _ m


theorem trail_advance (i : Marker) (c : Cmd) (m : c.row ∈ p.rows)
    (k : c.Pulse → i ∉ pool p.retire) : D.Trail p S (D.advance i c S) :=
  ⟨_,by trop,D.reach_advance S i c m k⟩

variable {h : Hist} {f : Fuel}

theorem trail_start (o : h.OK) : D.Trail h.permit S (D.start S h) := by
  refine ⟨(h.len : ℝˢ) * (netCap+1), by xrtrop +cash unfold [Hist.OK], ?_⟩
  suffices Reach (D.Play h.permit) (D.start S (h.take 0))
      ((h.len : ℝˢ) * (netCap+1)) (D.start S (h.take h.len)) by simpa
  apply reach_by_seq h.len (fun n => D.start S (h.take n)) (by legal) (by trop)
  intro n hn
  obtain ⟨c,e⟩ := h.take_succ hn
  have t : ((h.take n).snoc c).Prefix h := by rw [← e]; simp
  rw [e,D.start_snoc S (o.of_prefix t)]
  apply D.reach_advance
  · apply t.permit.1
    by_contra bad
    simp at bad
  intro j
  rw [h.permit_retire]
  exact wick_retire (by
    have a := t.retire_le
    rw [Hist.retire_snoc,ite_eq_left j] at a
    xrtrop +cash)

theorem fired_activate (o : h.OK) (b : Centered f)
    (e : h.permit ≤ p) (m : ∀ r, f.Uses r → r ∈ p.rows) :
    D.Fired p S (.burn f spring) (D.activate S h f) :=
  ((D.trail_start S o).mono e).fired_stage b m

theorem fired_activate_all (o : h.OK) (b : Centered f) :
    D.Fired (.all h.retire) S (.burn f spring) (D.activate S h f) :=
  D.fired_activate S o b (h.permit.le_all (by simp)) (fun _ _ => by simp)

end OAI.NumberTheory.RankCircuits.Harp.Instrument
