module

public import OAI.NumberTheory.ShaAV.SF.Chi.Pair
public import OAI.NumberTheory.ShaFiniteness.Chi.Burst
public import OAI.NumberTheory.ShaAV.SF.Activation.Day

/- Modified from ShaFiniteness.Chi.Walk; see also credits in ShaFiniteness. -/

/-!
# Path through the marker charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma branch_route (x : c.S.State) (g t σ) :
    c.P.branch σ (cut (c.P.route g (c.showFlag x)) t) =
    c.P.branch σ (c.S.realize c.slot (cut (c.S.meter.act (g σ) x) t)) := by
  rw [← c.cut_show, c.show_act, c.P.cut_route, c.P.cut_route,
    c.P.branch_act _ (d.script.rat_gates _), c.P.branch_act _ (d.script.rat_gates _)]
  rfl

lemma split_route (x : c.S.State) (g t) :
    c.P.Split (cut (c.P.route g (c.showFlag x)) t) := by
  rw [c.P.cut_route, c.cut_show]
  exact (c.S.tie.split _ (c.S.good _)).map (d.script.rat_gates _)

lemma cal_route (x : c.S.State) (g t) :
    c.P.Cal (cut (c.P.route g (c.showFlag x)) t) := by
  refine c.full.cal_split (c.split_route x g t) fun σ => ?_
  rw [c.branch_route]
  exact c.S.tie.cal_branch _ _ (c.S.good _)

variable (w : FinEmb d.K d.arena.p)

abbrev L := c.P.base (c.day w).v

abbrev R (x : ℝ) := c.P.shift (c.day w).v x (c.L w)

def cuts (v : VPlace d.K d.arena.p) (i : Fin c.dose.g.n) : c.S.tape.Cut :=
  (cut (c.dose.Q v) (c.dose.g i.succ) : c.S.states).val

/-- Path of lattices ending at the charged lattice. -/
def walk (j : Fin (c.dose.g.n + 1)) :=
  c.S.bases (c.dose.g.rush c.cuts j) c.slot (c.day w).v

lemma walk_zero : c.walk w 0 = c.L w := by rw [walk, Levels.rush_zero]; rfl

lemma walk_last : c.walk w (Fin.last _) = (c.day w).lat := by
  have e : c.dose.hist = c.dose.g.rounds c.cuts := c.S.charges_eq ..
  unfold walk
  rw [← Levels.rounds, ← e]
  rfl

namespace Duo
variable {c} (m : c.Duo)

abbrev A (t) := c.P.red (c.day w).v (cut (m.fst w) t)

abbrev B (t : ℝ) := c.P.red (c.day w).v (cut (m.snd w) (-t))

lemma calA (t) : c.P.Cal (cut (m.fst w) t) := c.cal_route ..

lemma calB (t : ℝ) : c.P.Cal (cut (m.snd w) (-t)) := c.cal_route ..

open Chi (multV pullV)

lemma path :
    Chi.Track (c.P.flow (c.day w).v) c.dose.g (c.walk w)
      (fun i => m.A w (pullV u c.q (c.dose.g i.succ))) := by
  refine c.S.track c.slot d.arena.unram w c.dose.g c.cuts
    (fun _ _ => c.S.tie.split _ (c.S.good _)) _
    (fun _ => c.split_route _ _ _) (fun _ => (m.calA w _).stable) fun i σ => ?_
  rw [fst, src, c.branch_route, cuts, c.cut_dose, m.send]
  rfl

include m in
lemma shrink : (c.day w).lat ≤ c.L w := by
  rw [← c.walk_last, ← c.walk_zero]
  exact (m.path w).shrink _

structure Sampler (t x : ℝ) : Prop where
  weighted : Chi.Weighted (c.day w).lat (m.A w t) (c.R w x)
  lo : c.cash - t * multV u c.q ≤ x
  hi : x ≤ c.cash - t * multV u c.q + scale c.q
  nonneg : 0 ≤ x
  bound : x ≤ 3 * c.cash

lemma sample {t} (ht : t ∈ Set.Icc (-u.P) u.P) :
    ∃ x, m.Sampler w t x := by
  let z := t * multV u c.q - c.cash
  have hz : c.dose.g.lo ≤ z ∧ z ≤ c.dose.g.hi := by
    have h : c.dose.g.lo = -(2*c.cash) := by rw [c.cash_eq]; exact Chi.loV ..
    rw [h, c.dose.hi]
    money only [ht.1,ht.2]
  obtain ⟨x,hx,kx,wt⟩ := (m.path w).weighted (c.P.stable_red _ (m.calA w t).stable) hz.1 hz.2
    (fun i h => c.P.red_mono _ (antitone_cut _ (by
      rw [pullV, div_le_iff₀ (Chi.mult_posV ..), ← c.cash_eq, ← le_sub_iff_add_le]
      exact h))) (fun i h => c.P.red_mono _ (antitone_cut _ (by
        rw [pullV, le_div_iff₀ (Chi.mult_posV ..), ← c.cash_eq, ← sub_le_iff_le_add]
        exact h.le)))
  rw [c.walk_last, c.walk_zero] at wt
  rw [c.dose.hi] at hx kx
  have hm : c.dose.g.mesh ≤ scale c.q / u.P ^ 2 := Chi.meshV ..
  refine ⟨x, wt, ?_, ?_, ?_, ?_⟩ <;> money only [ht.1,ht.2,hx,kx,hm]

end Duo
end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
