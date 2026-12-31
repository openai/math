module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Trial
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.VaultCoat
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Widening to the vault rectangles
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}


open Real EN

variable [BT.AptAPI.{0}] {G : Geo K}

lemma Bays.dist_only {ι : Type} [Fintype ι] (L : ι → Lab K)
    (x : ∀ i, Echo G (L i)) (i : ι) {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D) :
    dist 0 ((signal L x).point D)^2 -
        dist ((signal L (only L i (x i))).point t) ((signal L x).point D)^2 =
      (2*D*t - t^2) * (x i).variance := by
  simp only [signal,RayBeam.pi]
  rw [← tensPi_zero (Parts.pack L), dist_tensPi,dist_tensPi,← Finset.sum_sub_distrib,
      Finset.sum_eq_single i,only_self, ← (x i).start, (x i).ray ht hD,
      (x i).ray le_rfl hD]
  · ring
  · intro j _ hji
    rw [only_ne _ _ hji]
    exact sub_self _
  · simp


private lemma interp_pulse (a : Arcade m B) {L : Lab K} (x : Echo G L) :
    interp 0 (x.point a.horizon) a.slice = x.point a.pulse := by
  have h : a.pulse ≤ a.horizon := mul_le_of_le_one_left a.horizon_pos.le a.slice_lt.le
  have e := x.dir.interp_ray_div 0 a.pulse_pos.le h
  rwa [x.dir_ray a.horizon_pos.le, x.dir_ray a.pulse_pos.le,Arcade.pulse,
    mul_div_cancel_right₀ _ a.horizon_pos.ne'] at e

namespace Vault

variable (r : Vault A h m B) (v : Vocalist A p C)

private lemma sweep_base (u : ℝ) (y : State v.geo r.work) (z : State v.geo r.M.rest) :
    sweepD m (r.base v u) (r.M.board u y z)^2 =
      workerClock m * dist 0 y ^ 2 + workerClock m * dist 0 z ^ 2 := by
  rw [sweepD_sq]
  exact congrArg _ (r.M.board_dist_sq u 0 y 0 z) |>.trans (mul_add ..)

variable {r v} {μ : ℝ} {f : r.M.Prep v.vox}
    {x : r.w.Songs h p} {a : Arcade m B} {z : Echo v.geo r.M.rest}

namespace Heats

open Combinatorics.Langlands

variable [ResidueKit.{0}] [TangentAPI.{0,0}]
  (hr : r.Heats v μ) (hf : r.M.Fueled v f)
  (hx : r.Test v x) (hz : r.Tracks v x a.u z)

include hr hf hx hz

private lemma covers_bank (i : r.Index) :
    gap (r.locker v f a.H x)
        (genRed a.H (r.M.vaultBox v (cyl v.rep r.bank i (r.slips v x i)) ⊤)) ≤ r.loss a := by
  let y := signal r.bank (only r.bank i (r.echo v x i))
  let y' : Echo v.geo r.M.out := (y.tens 0).tens 0
  let d := r.energy v i - extra B
  have cut : tailCut v y' d = r.M.vaultBox v (cyl v.rep r.bank i (r.slips v x i)) ⊤ := by
    unfold y' y
    rw [tailCut.tens_left hr.singer, tailCut.tens_left hr.singer,tail_only v hr.singer]
    rfl
  let q := r.M.board a.u (y.point a.pulse) 0
  have test := Arcade.active (a:=a) (r.current v x) (r.base v a.u) q _ (E:=r.energy v i) hz
  have len : sweepD m (r.base v a.u) q ^ 2 = a.pulse^2 * r.energy v i := by
    unfold q
    rw [sweep_base,dist_self,zero_pow (by decide), mul_zero,add_zero,y.pace _ a.pulse_pos.le]
    unfold y
    rw [energy_only, hr.tunes hx]
  have step : (r.M.slit v.geo a.u).Step (y'.point a.pulse) q 1 := by
    have e : y'.point a.pulse = r.M.board 0 (y.point a.pulse) 0 := by
      simp only [Press.board,mul_zero, warm_zero,anchor_zero]; rfl
    rw [e]
    exact r.M.step_board ..
  rw [← cut]
  suffices sweepD m (r.base v a.u) q ≤ a.u*m.M ^ (0.1 : ℝ) ∧
      a.pulse*d + a.u * B^30 ≤ (r.current v x).due m (r.base v a.u) q from
    hr.cylinder hx hf a.pulse_pos step this.1 this.2
  refine test len ?_ (hr.size i)
  unfold q y
  rw [sweep_base, sweepD_sq,r.M.board_dist_sq, ← hr.tunes hx,Echo.energy]
  unfold pool
  linear_combination workerClock m * Bays.dist_only r.bank (r.echo v x) i a.pulse_pos.le a.horizon_pos.le

private lemma covers_rest :
    gap (r.locker v f a.H x) (genRed a.H (r.M.vaultBox v ⊤
      (tailCut v z (r.net v + z.energy m / 2)))) ≤ r.loss a := by
  let y : Echo v.geo r.M.out := RayBeam.tens 0 z
  let d := r.net v + z.energy m / 2
  have cut : tailCut v y d = r.M.vaultBox v ⊤ (tailCut v z d) := by
    rw [Press.vaultBox,Sash.box_top]
    exact tailCut.tens_right hr.singer ..
  let q := r.M.board a.u 0 (z.point a.horizon)
  have test := Arcade.passive (a:=a) (r.current v x) (r.base v a.u) q _
    (V:=z.energy m) (E:=(r.pool v x).energy m) hz
  have len : sweepD m (r.base v a.u) q ^ 2 = a.horizon ^ 2 * z.energy m := by
    unfold q
    rw [sweep_base,dist_self,zero_pow (by decide),mul_zero,zero_add,z.pace _ a.horizon_pos.le]
  have step : (r.M.slit v.geo a.u).Step (y.point a.pulse) (interp (r.base v a.u) q a.slice) 1 := by
    have e : y.point a.pulse = r.M.board 0 0 (z.point a.pulse) := by
      simp only [Press.board,mul_zero, warm_zero,anchor_zero,zero_tens_zero]; rfl
    have eq : interp (r.base v a.u) q a.slice = r.M.board a.u 0 (z.point a.pulse) := by
      unfold q base Press.base Press.board
      rw [interp_tens,interp_self,interp_pulse]
    rw [e,eq]
    exact r.M.step_board ..
  rw [← cut]
  suffices sweepD m (r.base v a.u) (interp (r.base v a.u) q a.slice) ≤ a.u*m.M ^ (0.1 : ℝ) ∧
      a.pulse*d + a.u * B^30 ≤ (r.current v x).due m (r.base v a.u) (interp (r.base v a.u) q a.slice) from
    hr.cylinder hx hf a.pulse_pos step this.1 this.2
  have price : d = ((r.current v x).energy m + z.energy m - (r.pool v x).energy m)/2 - extra B := by
    unfold d net pool gross
    have e : (r.pool v x).energy m = ∑ i, r.energy v i :=
      (signal_energy ..).trans (Finset.sum_congr rfl fun i _ => hr.tunes hx i)
    rw [current_energy hx, ← e]
    ring
  rw [price]
  refine test len ?_ (hr.energy hx) ((current_energy hx).le.trans (Stock.energy_le hr.leaves a))
  unfold q
  rw [sweepD_sq,r.M.board_dist_sq,dist_self,zero_pow (by decide),add_zero]
  exact (r.pool v x).pace _ a.horizon_pos.le

omit hx hz

theorem solvent : r.Solvent v f where
  toValid := hr.toValid
  funds a := by
    refine ⟨_, balance hr.leaves hr.toValid a, fun x hx => ?_⟩
    obtain ⟨z,hz⟩ := hr.tracks hx a.pos
    refine ⟨tailCut v z (r.net v + z.energy m / 2), ?_, hr.shows hx hf a, ?_⟩
    · exact Bond.size (x:=z) le_rfl hr.singer
    rw [cache,r.M.vaultBox_inf]
    refine (gap_inf₂_right ..).trans ((add_le_add ((gap_inf_cost ..).trans
      (Finset.sum_le_sum fun i _ => hr.covers_bank hf hx hz i))
      (hr.covers_rest hf hx hz)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    apply le_trans _ (save hr.leaves a)
    growth [a.riches,r.loss_pos a,hr.count,Nat.cast_nonneg (α:=ℝ) (Fintype.card r.g.Color)]

end Heats
end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
