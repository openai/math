module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Supports
public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

/-!
# Maximum principle for volume

First we transfer the principle for generators (MH §B1) to a PP
presentation with varying output. Then we derive several disk
maximum principles at the cloud ultrafilter level.
-/

public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk
open Filter Metric Presentation ShiftedLattice

section
variable {X Y : Type} [Fintype X]

theorem cond_push (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  classical
  unfold PP.cond PP.push Gen.push Gen.rows
  congr 1
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem diff_mul {I K L : Type} [Fintype K] {s : Set ℂ}
    {M : ℂ → Matrix I K ℂ} {N : ℂ → Matrix K L ℂ}
    (hM : ∀ i k, DiffContOnCl ℂ (fun z => M z i k) s)
    (hN : ∀ k l, DiffContOnCl ℂ (fun z => N z k l) s) (i l) :
    DiffContOnCl ℂ (fun z => (M z * N z) i l) s where
  differentiableOn := DifferentiableOn.fun_sum (fun _ _ => (hM _ _).1.mul (hN _ _).1)
  continuousOn := continuousOn_finsetSum _ (fun _ _ => (hM _ _).2.mul (hN _ _).2)

variable [Fintype Y]

/-- Subharmonic volume of a PP presentation with holomorphic output matrix.
Requires continuous dependence on the closed disk, holomorphic on the
interior, no loss of surjectivity. See also `exists_subharmonicLimit_push` for the version
not requiring surjectivity outside the disk. -/
theorem subharmonicLimit_push (p : PP X) (b : VolumeData) {r : ℝ} (hr : 0 < r)
    {M : ℂ → Matrix Y X ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => M z i j) (ball 0 r))
    (hs : ∀ z, Surj (M z)) :
    SubharmonicLimit (fun z => (p.push (M z) (hs z)).total b) (closedBall 0 r) := by
  simp only [PP.total, cond_push, sub_eq_add_neg]
  have h : ∀ (i : p.K ⊕ Y) (j : p.portLayout.port),
      DiffContOnCl ℂ (fun z => (p.push (M z) (hs z)).gen.mat i j) (ball 0 r) := by
    classical
    refine diff_mul (N := fun _ => p.gen.mat)
      (M := fun z => Matrix.fromBlocks 1 0 0 (M z)) ?_ (fun _ _ => diffContOnCl_const)
    rintro (_|_) (_|_) <;> first | exact diffContOnCl_const | exact hd _ _
  refine SubharmonicLimit.add_const ?_ (-(p.cond.total b))
  refine Gen.dsh_total (X := p.K ⊕ Y) b p.portLayout
    (M := fun z => (p.push (M z) (hs z)).gen.mat)
    (fun z => (p.push (M z) (hs z)).gen.surj)
    (fun i j => (h i j).continuousOn_ball) ?_
  rw [interior_closedBall _ hr.ne']
  exact fun i j => (h i j).differentiableOn

/-- Return a SubharmonicLimit function giving volume on the disk (no outside assumptions). -/
theorem exists_subharmonicLimit_push (p : PP X) (b : VolumeData) {r : ℝ} (hr : 0 < r)
    {M : ℂ → Matrix Y X ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => M z i j) (ball 0 r))
    (hs : ∀ z, ‖z‖ ≤ r → Surj (M z)) :
    ∃ f, SubharmonicLimit f (closedBall 0 r) ∧
      ∀ z (hz : ‖z‖ ≤ r), f z = (p.push (M z) (hs z hz)).total b := by
  classical
  let N (z : ℂ) := if ‖z‖ ≤ r then M z else M 0
  have hn z : Surj (N z) := by
    unfold N; split
    · exact hs _ ‹_›
    · exact hs _ (by simpa using hr.le)
  have he : Set.EqOn N M (closedBall 0 r) :=
    fun _ hz => ite_eq_left (mem_closedBall_zero_iff.mp hz)
  have hd' (i j) : DiffContOnCl ℂ (fun z => N z i j) (ball 0 r) :=
    DiffContOnCl.mk_ball
      ((hd i j).1.congr (fun _ hz => by rw [he (ball_subset_closedBall hz)]))
      ((hd i j).continuousOn_ball.congr (fun _ hz => by rw [he hz]))
  refine ⟨_, subharmonicLimit_push p b hr hd' hn, fun z hz => ?_⟩
  congr 2
  exact ite_eq_left hz

end

variable {ι : Type} [Sound] {W : Env ι} {d : Bulk ι} {X Y : Frame ι}
    {r : ι → ℝ}

/-- Presentation lattice pushforward volume represented by SubharmonicLimit functions.
Volume is a trimmed class; in particular a real limit if finite. -/
theorem exists_subharmonicLimit_trim (hr : ∀ i, 0 < r i)
    (x : Lat W d X) (Y : Frame ι)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (hs : ∀ i z, ‖z‖ ≤ r i → Surj (M i z)) :
    ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) (closedBall 0 (r i))) ∧
      ∀ z : ι → ℂ, ∀ hz : ∀ i, ‖z i‖ ≤ r i,
        trim W.U (fun i => f i (z i)) =
          vol (x.push Y _ (fun i => hs i _ (hz i))) := by
  choose g h k using fun i => exists_subharmonicLimit_push (x.rep.pp i) (W.bell i) (hr i) (hd i) (hs i)
  refine ⟨fun i z => g i z / d i, fun i => (h i).div_nonneg (d.pos i).le, fun z hz => ?_⟩
  simp only [k _ _ (hz _), Lat.push, Rep.vol_lat, Rep.vol, Rep.push_pp]

omit [Sound] in
theorem subharmonicLimit_max {s : ℝ} (hs : 0 < s) {f : ℂ → ℝ} (hf : SubharmonicLimit f (closedBall 0 s)) :
    ∃ z, ‖z‖ = s ∧ ∀ y, ‖y‖ ≤ s → f y ≤ f z := by
  obtain ⟨z,hz,h⟩ :=
    (hf.upperSemicontinuousOn.mono sphere_subset_closedBall).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr hs.le) (isCompact_sphere ..)
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, fun y hy =>
    hf.le_const_closedBall hs (fun _ ha => h ha) y (mem_closedBall_zero_iff.mpr hy)⟩

/-- The volume of the pushforward lattice along holomorphic output matrices
is maximized somewhere on the circle. -/
theorem max_push (hr : ∀ i, 0 < r i)
    (x : Lat W d X) (Y : Frame ι)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (hs : ∀ i z, ‖z‖ ≤ r i → Surj (M i z)) :
    ∃ z : ι → ℂ, ∃ hz : ∀ i, ‖z i‖ = r i,
      ∀ y : ι → ℂ, ∀ hy : ∀ i, ‖y i‖ ≤ r i,
        vol (x.push Y _ (fun i => hs i _ (hy i))) ≤
          vol (x.push Y _ (fun i => hs i _ (hz i).le)) := by
  obtain ⟨f,hf,e⟩ := exists_subharmonicLimit_trim hr x Y hd hs
  choose z hz h using fun i => subharmonicLimit_max (hr i) (hf i)
  refine ⟨z,hz, fun y hy => ?_⟩
  rw [← e y hy, ← e z (fun i => (hz i).le)]
  exact trim_mono (Eventually.of_forall fun i => h i _ (hy i))

theorem max_merge (hr : ∀ i, 0 < r i) (x : Lat W d X) (y : Lat W d Y)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i))) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = r i) ∧
      ∀ w : ι → ℂ, (∀ i, ‖w i‖ ≤ r i) →
        vol (x.merge y (fun i => M i (w i))) ≤ vol (x.merge y (fun i => M i (z i))) := by
  have h (i : ι) (j : Y i) (k : X i ⊕ Y i) :
      DiffContOnCl ℂ (fun z => Matrix.fromCols (M i z) 1 j k) (ball 0 (r i)) := by
    cases k
    · exact hd _ _ _
    · exact diffContOnCl_const
  obtain ⟨z,hz,h⟩ := max_push hr (x.sum y) Y h (fun _ _ _ => Surj.codiag _)
  exact ⟨z,hz,h⟩

/-- If holomorphic matrices give arrows at the boundary, they also do
throughout the disk. No cost bound or regularity of the volume required. -/
theorem max_arrow (hr : ∀ i, 0 < r i) {x : Lat W d X} {y : Lat W d Y}
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → x.Arrow y (fun i => M i (z i)))
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ r i) :
    x.Arrow y (fun i => M i (w i)) := by
  obtain ⟨z,hz,k⟩ := max_merge hr x y hd
  exact Lat.arrow_iff_merge_vol.mpr (le_antisymm
    ((k w hw).trans_eq (Lat.arrow_iff_merge_vol.mp (h z hz)))
    (vol_mono (Lat.merge_le.mp le_rfl).2))

variable {A B : ThermalReg W.thermalScale}

theorem max_sends (hr : ∀ i, 0 < r i) {x : Cell W A} {y : Cell W B}
    {M : ∀ i, ℂ → Matrix (B i) (A i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → Sends x y (fun i => M i (z i)))
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ r i) :
    Sends x y (fun i => M i (w i)) := by
  have hp := (h (fun i => r i) (by simp [fun i => abs_of_pos (hr i)])).peer
  refine ⟨hp, max_arrow hr hd ?_ hw⟩
  intro z hz
  exact (h z hz).arrow

namespace Pad
open Topology

/-- The pad volume, evaluated even on moving inputs, is given by the limit
of a family of subharmonic functions. -/
theorem exists_subharmonicLimit (S : Pad W A) :
    ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) (closedBall 0 1)) ∧
      ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        Tendsto (fun i => f i (z i)) W.U (𝓝 (vol (S z))) := by
  obtain ⟨f,h,e⟩ := exists_subharmonicLimit_trim (fun _ => one_pos)
    (S.x.val.rescale S.peer.fits) A S.diff_entry (fun i _ => S.surj i)
  refine ⟨f,h, fun z hz => trim_tendsto_iff.mp ?_⟩
  rw [e z hz, (S.pushes z hz).push, ← Cell.liftH_vol, liftH_ht]

/-- A pad has maximal volume somewhere on the circle. -/
theorem vol_max (S : Pad W A) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, r i ≤ 1) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = r i) ∧
      ∀ y : ι → ℂ, (∀ i, ‖y i‖ ≤ r i) → vol (S y) ≤ vol (S z) := by
  obtain ⟨f,hf,e⟩ := S.exists_subharmonicLimit
  choose z hz k using fun i => subharmonicLimit_max (hr i)
    ((hf i).mono (closedBall_subset_closedBall (h i)))
  exact ⟨z,hz, fun y hy =>
    le_of_tendsto_of_tendsto'
      (e y (fun i => (hy i).trans (h i))) (e z (fun i => (hz i).le.trans (h i)))
      (fun i => k i _ (hy i))⟩

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk
