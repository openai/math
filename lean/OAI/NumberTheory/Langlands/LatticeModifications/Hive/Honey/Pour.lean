module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Alpha
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.RailLaw.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Shift.Turn
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Split bill calibration. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix Period Rates Filter Real Shift
open scoped Matrix.Norms.Operator

set_option autoImplicit false

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℝ}

private theorem swiped {i j : Bool} (hne : i ≠ j) (hb : swipe i j ≠ 0) :
    i = true ∧ j = false ∧ swipe true false = 1 := by
  cases i <;> cases j <;>
    simp_all [swipe, transvection, single, one_apply]

private theorem ready (v : Bool → Sheet p ι) (w : Matrix ι ι ℝ)
    (feed : (v false).Feeds (v true) 1) (size : ‖w‖ ≤ pot s 0.010)
    (arch : (v false).arch (v true) 1 = w) :
    Sheet.Ready v s swipe (fun _ _ => w) where
  feeds hne hb := by
    obtain ⟨rfl,rfl,e⟩ := swiped hne hb
    rw [e]; exact feed
  size _ _ := size
  near hne hb := by
    obtain ⟨rfl,rfl,e⟩ := swiped hne hb
    rw [e, arch, sub_self, norm_zero]
    exact (exp_pos _).le

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

private theorem pour (rail : RailLaw) {x : Bool} {D γ : ℝ}
    (T : Bool → Traj p (S.Idx none)) (g b : GL (S.Idx none) ℚ_[p.val])
    (sane : ∀ r, (T r).Sane)
    (bounds : ∀ r, Fr.Bounds g b (T r).M D)
    (top : ∀ r, ((T r).Λ.atP g).Thick (body s))
    (bot : ∀ r, ((T r).Λ.atP b).Thick (body s))
    (α : GL (S.Idx none) ℚ) (A : GL (S.Idx none) ℝ)
    (arch : (T false).Λ.trans (T true).Λ α = A)
    (size : ‖A.val‖ ≤ pot s 0.010)
    (ag : lat (castQ _ α * g) ≤ lat g)
    (ab : lat (castQ _ α * b) ≤ lat b)
    (away : ∀ (q : ℕ) [Fact q.Prime], q ≠ p.val →
      lat (castQ _ α * (T false).Λ.fin q) ≤ lat ((T true).Λ.fin q))
    (join : ∀ u,
      let d := D * exp (-u)
      Fr.span d ((T true).M u) ⊔ Fr.span d (Fr.rat (castQ _ α) * (T false).M u) =
      Fr.span d ((T (!x)).M u))
    (height : Fr.height (T false).M = Fr.height (T true).M - γ) :
    SplitBill s D γ (fun _ _ => A.val) x T := by
  let base := fun r => leaf (T r) g b D
  have ok (r) : (base r).Valid s D (T r) :=
    valid_leaf (sane r) (bounds r) (top r) (bot r)
  let v := fun r : Bool =>
    if r then base true else
      leaf (turn α (T false)) (castQ _ α * g) (castQ _ α * b) D
  have valid (r) : (v r).Valid s D (T r) := by
    cases r with
    | false => exact valid_turn α (sane false) (bounds false) (top false) (bot false)
    | true => exact ok true
  have feeds : (v false).Feeds (v true) 1 := {
    g y hy := by rw [one_smul]; exact ag hy
    b y hy := by rw [one_smul]; exact ab hy
    away q _ ne y hy := by rw [one_smul]; exact away q ne hy }
  refine ⟨v, valid, ready v _ feeds size ?_, fun h hh => ?_⟩
  · rw [Sheet.arch, Rat.cast_one, one_smul, ← arch, Period.trans]
    congr 1
    change (T true).Λ.real * ((T false).Λ.real * _)⁻¹ = _
    rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
  · calc
      _ = h * (Fr.height (T (!x)).M - Fr.height (T true).M) :=
        rail valid (by decide) feeds (ok (!x)) rfl (fun u _ => join u) hh.1.le hh.2
      _ = _ := by
        cases x <;> simp [height, mul_comm h]

private theorem family
    {l : S.Scope p} {a o} (X : l.Plate a o)
    (d : S.Dial) (j : ℝ) :
    ((X.path d none j).Λ = X.mainΛ d) ∧
    ∀ n, (X.path d none j).Λ.atP (X.rung none n) = X.period d none n :=
  ⟨rfl, fun _ => rfl⟩

public theorem make (alpha : AlphaLaw) (leak : LeakLaw) (rail : RailLaw) : Raw := by
  intro F _ _ S p l a o i t clash
  obtain ⟨α,rigid⟩ := alpha l _ clash.split clash.diff
  obtain ⟨A,arch⟩ := rigid.arch a (pattern i t false) (pattern i t true)
  refine ⟨_, leak.positive clash.ordered i, exp (1 - t (S.clock.onset (.inl i))), exp_pos _, ?_⟩
  have hg : Tendsto (fun s => pot s 0.010) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hg.eventually (eventually_ge_atTop ‖A.val‖)] with s hs
  refine ⟨fun _ _ => A.val, ?_⟩
  intro x X hx j hj D hd _ shallow m bar
  obtain ⟨join,height⟩ := leak.leak clash.ordered hx (i := i) (rigid.split x)
    (by rintro rfl; exact rigid.other) j
  refine pour rail _ _ _ bar.sane bar.bounds ?_ ?_ α A ?_ hs
    (rigid.donor X _) (rigid.donor X _) ?_ ?_ height
  · intro r; rw [(family ..).2]; exact bar.thick_neg _
  · intro r; rw [(family ..).2]; exact bar.thick_pos _
  · rw [(family ..).1, (family ..).1]
    exact arch X
  · rw [(family ..).1, (family ..).1]
    intro q _
    exact rigid.away X _ _ q
  specialize join D hd.le (fun k => Fr.ideal_anti ?_ (shallow k))
  · rw [mul_comm _ D]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_sub hj.2.le le_rfl)) hd.le
  · cases x <;> exact join

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
