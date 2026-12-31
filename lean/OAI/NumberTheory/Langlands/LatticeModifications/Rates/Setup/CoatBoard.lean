module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.MixedBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CoatAlarm
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.Direction

/-!
# Isolated coats and blocking cuts
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace Setup
open Lab EN Real Compression Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {t : Tuner} {G : Geo K}

variable {q : Setup A t h s}

lemma flow_one (q : Setup A t h s) : Reel.Flow q.level 1 := ⟨by simp,by simp +contextual⟩

lemma ready_one (x : q.R.Paint h p) (F : q.R.Swatch h) : x.Ready s 1 F := by
  intro b
  constructor <;> simp +contextual

variable [GenericKit.{0}] [VelocityKit.{0}]

def Isolated (x : State G q.work) (i : q.Index) (y : State G (q.bank i)) :=
  ∃ t, x = pool t ∧ t i = y ∧ ∀ j, j ≠ i → t j = 0

namespace Isolated

variable {x : State G q.work} {i : q.Index} {y : State G (q.bank i)} (hx : Isolated x i y)
include hx

lemma dist_sq : dist 0 x ^ 2 = dist 0 y ^ 2 := by
  obtain ⟨t,rfl,rfl,ht⟩ := hx
  rw [← pool_zero,pool_dist,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rfl
  · intro j _ ne
    simp [ht j ne]

lemma due (v : q.BankRays G) :
    (signal q.bank v).due q.m 0 x = (v i).due q.m 0 y := by
  obtain ⟨t,rfl,rfl,ht⟩ := hx
  change workerClock q.m * beta (RayBeam.pi q.banks v).dir 0 (pool t) = _
  rw [← pool_zero,pool,pool,beta_beam_pi,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rfl
  · intro j _ ne
    rw [ht j ne,Pi.zero_apply,beta_self]

end Isolated

namespace Backdrop

variable {g : q.Circuit} (d : Backdrop G g)

lemma iso (m : Mill q) (F : q.R.Swatch h) (z : q.R.Temp) (i : q.Index) (r : ℝ) :
    Isolated (d.view (m.wire 1 F) (r • q.g.only i z)) i ((d.note z i).point r) := by
  refine ⟨(fun j => (d.note (q.g.only i z) j).point r),
    d.views_tied _ (m.routed (flow_one q) F) _ ?_, d.point_only z i r, fun j ne => ?_⟩
  · intro b j k hj
    by_cases h : j = k
    · rw [h]
    · simp [h] at hj
  · dsimp only
    rw [d.note_zero (i:=j)]
    · rfl
    · intro k
      simp [Reel.Groups.only,k.prop,ne]

lemma free (m : Mill q) (F : q.R.Swatch h) (z : q.R.Temp) (r : ℝ) :
    let z := r • q.g.only none z
    d.view (m.wire 1 F) z = pool (store (q.temp G z)) := by
  dsimp only
  refine (d.views_tied _ (m.routed (flow_one q) F) _ ?_).trans ?_
  · intro b j k hj
    by_cases h : j = k
    · rw [h]
    · simp [h] at hj
  · congr 1
    ext i
    cases i with
    | none => exact d.idle _
    | some i =>
      simp only [store,temp,Pi.smul_apply,Reel.Groups.only]
      have e (j : q.g.Part (some i)) := j.prop
      simp [e,tensPi_zero]

end Backdrop

variable [ShellAPI] [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]
  {Q : Choir A G p} {a : Arcade q.m (cap s)}

private lemma beta_anchor {L} (x : Echo G L) (r : ℝ) :
    beta x.dir 0 (anchor G L r) = r * lon (x.point 1) := by
  rw [beta,anchor,busemann_warm,x.dir_ray zero_le_one,Tits.busemann_self]
  ring

private lemma unpack (T : q.R.Film h p) (z : q.R.Temp) :
    (signal q.bank (q.echo Q T)).due q.m 0 (pool (store (q.temp G z))) =
      workerClock q.m * (∑ j, z j * lon ((q.band.note Q j (T j)).point 1)) := by
  change workerClock q.m * beta (RayBeam.pi q.banks (q.echo Q T)).dir 0
    (pool (store (q.temp G z))) = _
  rw [← pool_zero,← store_zero,pool,pool,beta_beam_pi, ← Fintype.sum_fiberwise q.g.group]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change beta (RayBeam.pi (q.letters i) (fun j => q.band.note Q j.val (T j.val))).dir
    (store 0 i) (store (q.temp G z) i) = _
  erw [store,store,beta_beam_pi]
  exact Finset.sum_congr rfl fun j _ => beta_anchor (q.band.note Q j.val (T j.val)) _

namespace Screen

lemma income (hs : q.Screen Q) {T : q.R.Film h p} (ht : Reel.Reasonable T (body s))
    {z : q.R.Temp} (hz : a.Temps z) :
    |(signal q.bank (q.echo Q T)).due q.m 0 (pool (store (q.temp G z))) - q.salary G z| ≤
      a.tick := by
  rw [unpack,Finset.mul_sum]
  change |(∑ j, _) - (∑ j, _)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (hs.sum_wt (u:=a.u*cap s ^ 6/cap s ^5000) (by positivity) ?_).trans ?_
  · intro j
    have h := hs.pre.longitude hs.fits hs.valid j (ht j).1 (ht j).2
    rw [Reel.wt_eq,mul_assoc, mul_left_comm _ (z j) (q.cal G j), ← mul_sub, ← mul_sub,
      abs_mul,abs_mul,abs_of_pos (workerClock_pos q.m),abs_of_nonneg (hz.1 j)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hz.2 j) h (abs_nonneg _)
      (by positivity)) (workerClock_pos q.m).le).trans_eq (by ring)
  · growth unfold [Arcade.tick] [a.riches,a.pos]

end Screen

private lemma warm {Z : q.R.Slate} (hz : Z.Fits s a.u) (j)
    {w : ℝ} (hw : 0 < w) (h : w ≤ cap s ^ 3) :
    a.Temps (w • q.g.only j Z.t) := by
  have hi (i) : q.g.only j Z.t i ∈ Set.Icc 0 (cap s * a.u) := by
    unfold Reel.Groups.only
    split
    · exact hz i
    · exact ⟨le_rfl,by positivity⟩
  refine ⟨fun i => mul_nonneg hw.le (hi i).1, fun i => ?_⟩
  refine (mul_le_mul h (hi i).2 (hi i).1 (by positivity)).trans ?_
  growth [a.riches,a.pos]

namespace Screen

variable (hs : q.Screen Q) {P : q.R.Plan q.g} (fit : P.Fits q.level s a.u)
    {F : q.R.Swatches h} {m : Mill q} (d : Backdrop G (m.wire P.early F.early)) (i : q.g.Color)
include hs fit

lemma free {T} (ht : Reel.Reasonable (T : q.R.Film h p) (body s))
    (width : a.H ≤ a.u * cap s) :
    AllowsFree a (d.note (P.coat i).t none)
      (q.salary G (q.g.only none (P.coat i).t) - a.u / cap s / 4)
      (q.echo Q T none) := by
  let w := cap s ^ 3
  have hw : 0 < w := by unfold w; positivity
  have hz := warm (fit.coat i) none hw le_rfl
  have e := d.iso m F.late (P.coat i).t none w
  refine ⟨w,hw,?_,?_⟩
  · rw [← (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e.dist_sq]
    exact hs.cool d _ a _ hz
  · rw [← e.due (q.echo Q T), d.free]
    have h := (abs_le.mp (hs.income ht hz)).1
    rw [map_smul,smul_eq_mul] at h
    have cost : a.H + 2*a.tick ≤ w * (a.u / cap s / 4) := by
      unfold w
      growth unfold [Arcade.tick] [width,a.Hpos,a.pos,a.riches]
    linarith only [h,cost]

lemma alarm {x w}
    (rep : q.Repels Q a.u a.H P F i x w) :
    Alarm a (d.note (P.coat i).t (some i))
      (q.salary G (q.g.only (some i) (P.coat i).t) + (P.coat i).ell + a.u / cap s / 2)
      x w := by
  obtain ⟨T,b,ht,hx,hb,ready,u,D,hu,leu,hD,leD,cover⟩ := rep
  let y := Function.update (q.echo Q T) (some i) x
  have hy (j) : Mimes q.m s a.u (y j) (q.echo Q T j) := by
    by_cases h : j = some i
    · subst j
      simpa [y] using hx
    · unfold y
      rw [Function.update_of_ne h]
      exact mimes_self _ _ a.pos.le _
  have hz := warm (fit.coat i) (some i) hu leu
  have price := (abs_le.mp (hs.priced m hb fit.early (flow_one q)
    ready (ready_one b F.late) hz d ht hy)).1
  have e := d.iso m F.late (P.coat i).t (some i) u
  unfold y at price
  rw [one_mul,e.due,map_smul,smul_eq_mul,Function.update_self] at price
  dsimp only at cover
  refine ⟨u,D,hu,hD,leD,?_⟩
  rw [← e.dist_sq,hs.temp_sq]
  have cost : a.tick ≤ a.u / cap s + u * (a.u / cap s / 2) + a.H := by
    growth unfold [Arcade.tick] [a.pos,a.Hpos,a.riches,hu]
  linear_combination price + cover + cost

end Screen
end Setup
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
