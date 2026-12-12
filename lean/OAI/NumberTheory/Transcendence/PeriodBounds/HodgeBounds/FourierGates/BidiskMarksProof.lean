module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BidiskMarks
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal

/-!
# Raw window results

Also code adaptations of Schanuel.Window and of (earlier) FourierGates.IrisProof.
Reuses flag and spin arguments. Phase-mixing lemma uses
Dabs as in TensorArrays.Mingle and zero excess argument as in TensorArrays.Gores;
argument and credit moved from FourierGates.IrisProof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window ShiftedLattice
open TensorArrays Matrix Reel
open scoped Kronecker

variable {ι : Type} (w : Board ι) (X : Frame ι) (i : ι) (p : Fin w.P)

private lemma unit (i) :
    turn w X i * (turn w X i)ᴴ = 1 ∧ (turn w X i)ᴴ * turn w X i = 1 := by
  simp [turn, conjTranspose_kronecker, ← mul_kronecker_mul,
    dft_conjTranspose_mul, dft_mul_conjTranspose]

-- innovation takes constrained v to s iff
private lemma playback (x : Tablet (Field w X i)) (v : x.clay.Var → ℂ) (s) :
    (ip w X p i x).Sol v s ↔
    ∃ t, x.Sol v (((turn w X i)ᴴ * blot p w.m X i) *ᵥ t) ∧ read p w.m X i *ᵥ t = s := by
  unfold Reel.ip
  rw [Tablet.sol_push]
  refine exists_congr fun t => and_congr ?_ Iff.rfl
  rw [Tablet.sol_pull, Tablet.sol_push]
  constructor
  · rintro ⟨z,h,e⟩
    rwa [← mulVec_mulVec, ← e, mulVec_mulVec, (unit ..).2, one_mulVec]
  · exact fun h => ⟨_,h,by rw [mulVec_mulVec, ← Matrix.mul_assoc, (unit ..).1, Matrix.one_mul]⟩

private lemma play_mix (mix : Blend.Laws) {I J Y : Type}
    [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    (d : Tablet Y) (M : Matrix J I ℂ) {L} (h : ∀ j k, ‖M j k‖ ≤ L) :
    (strip (fun _ => d)).Literal (strip (fun _ => d)) (M ⊗ₖ 1) .arch L := by
  apply Tablet.Literal.source
  apply Tablet.Literal.target
  exact (mix.recipe _ _ _ d M .arch h).literal

public lemma LiteralRepeat.of_prerequisites (mix : Blend.Laws) : LiteralRepeat := by
  intro ι w X i p d L hL
  let U := (turn w X i)ᴴ * blot p w.m X i
  let S := read p w.m X i
  let block := rd (port p (w.m i)) * dft (w.N i)
  have cheap (j k) : ‖block j k‖ ≤ L := by
    unfold block
    rw [rd_mul]
    exact (norm_dft_apply_le ..).trans hL
  have split : block ⊗ₖ 1 = S * Uᴴ := by
    unfold U S Window.read turn blot block
    rw [conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, see_cut]
  constructor
  · obtain ⟨M,h₁,h₂⟩ := play_mix mix d block cheap
    have iso : Uᴴ * U = 1 := by
      unfold U
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (turn w X i), (unit ..).1, Matrix.one_mul, blot_iso]
    rw [split] at h₂
    refine ⟨M,h₁,fun v s h => ?_⟩
    obtain ⟨t,g,rfl⟩ := (playback ..).mp h
    have e := h₂ g
    rw [mulVec_mulVec, Matrix.mul_assoc, iso, Matrix.mul_one] at e
    rw [one_mulVec]
    exact e
  · obtain ⟨M,h₁,h₂⟩ := play_mix mix d blockᴴ (L := L) (by simpa using (fun j k => cheap k j))
    have back := congrArg conjTranspose split
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul S,
      conjTranspose_conjTranspose] at back
    rw [back] at h₂
    refine ⟨M,h₁,fun v s h => (playback ..).mpr ⟨Sᴴ *ᵥ s, ?_, ?_⟩⟩
    · rw [mulVec_mulVec]
      exact h₂ h
    · rw [mulVec_mulVec, read_epi]

private lemma Board.phase {J Y : Type} [Fintype J] [Fintype Y] [DecidableEq J] [DecidableEq Y]
    (p : J → Tablet Y) (f : J → ℂ) {L : ℝ} (h : ∀ j, ‖f j‖ ≤ L) :
    (strip p).Literal (strip p) (diagonal f ⊗ₖ 1) .arch L := by
  classical
  apply Tablet.Literal.target
  apply Tablet.Literal.source
  apply Tablet.Literal.rows
  intro i
  apply Tablet.Literal.cols
  intro j
  by_cases e : i = j
  · subst j
    convert (Tablet.Witness.scalar (f := .arch) (p i) (f i) (h i)).literal using 1
    ext; simp
  · convert Tablet.Literal.zero (f := .arch) (L := L) (p j) (p i) using 1
    ext; simp [e]

public lemma rawWindows : RawWindows := by
  intro ι _ w X F d I
  have tel x : ∑ p, vol (I p x) = vol x :=
    (latRun_vol _).trans (Lat.vol_push_unitary _ _ _ _ (fun _ => (unit ..).1) (fun _ => (unit ..).2))
  refine ⟨tel, fun x y t => ?_, fun a ha => ?_⟩
  · have sliding p : I p (shift y (-t)) = shift (I p y) (-t) := by
      unfold I Reel.apply latRun latTail
      rw [Lat.push_shift, Lat.pull_shift, Lat.push_shift]
    unfold gap
    rw [Finset.sum_sub_distrib, tel x, sub_le_sub_iff_right, ← tel (_ ⊔ _)]
    refine Finset.sum_le_sum fun p _ => ?_
    have mono : Monotone (I p) := fun _ _ h =>
      Lat.push_mono (Lat.pull_mono (Lat.push_mono h _ _ _) _ _ _) _ _ _
    rw [← sliding]
    exact vol_mono (sup_le (mono le_sup_left) (mono le_sup_right))
  · let x : Start w X F d := TensorArrays.Tray.lat F.C ha
    let phase (i) := diagonal (fun j : Fin (w.N i) => ((sample j : ℂ) ^ w.m i)⁻¹)
    have fixed : x.Arrow x (fun i => phase i ⊗ₖ 1) := by
      change AmbientLattice.Arrow (TensorArrays.Tray.lat F.C ha) (TensorArrays.Tray.lat F.C ha) _
      nth_rw 2 [← shift_zero (TensorArrays.Tray.lat F.C ha)]
      exact TensorArrays.Tray.arrow_literal F.C ha ha fun r hr => .of_forall fun i => Board.phase _ _ (fun j =>
        (by simpa using Real.one_le_exp (div_pos hr (F.C.t_pos i)).le))
    refine latRun_antitone _ (Lat.push_arrow.mpr ?_)
    exact ((x.arrow_push _ _ (turn_surj w X)).comp fixed).congr (.of_forall fun i => by
      rw [turn, ← mul_kronecker_mul, ← mul_kronecker_mul, spin_dft])

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
