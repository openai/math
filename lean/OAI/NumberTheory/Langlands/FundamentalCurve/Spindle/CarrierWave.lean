module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Interference

/-!
# A plane probe at scalar amplitude and phase
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

section
variable {ι : Type} (p : Matrix ι (Fin 2) ℝ)

def wave (p : Matrix ι (Fin 2) ℝ) (u : unitary M.Mat) (r : ℝ) (x : Plane) : M.Probe ι :=
  r • castProbe M p x u

lemma cast_add (x y : Plane) (u : M.Mat) :
    castProbe M p (x+y) u = castProbe M p x u + castProbe M p y u := by
  funext i; simp [castProbe, Matrix.mulVec_add, add_smul]

lemma wave_add (u : unitary M.Mat) (r x y) :
    wave p u r (x+y) = wave p u r x + wave p u r y := by rw [wave, cast_add, smul_add]; rfl

lemma wave_one (x : Plane) : wave (M := M) p 1 1 x = castProbe M p x 1 := by
  rw [wave, one_smul]; rfl

lemma wave_smul (a : ℝ) (u : unitary M.Mat) (r x) :
    wave (a • p) u r x = wave p u (r*a) x := by
  funext i
  simp [wave, castProbe, Matrix.smul_mulVec, mul_smul]

lemma wave_sq (u : unitary M.Mat) (r x) :
    M.square (wave p u r x) = r^2 • slotSq M p x := by
  rw [wave, M.square_smul]
  congr 1
  ext i j : 1
  simp [slotSq, ModeAlg.square, ModeAlg.dyad, castProbe]

lemma wave_duo (u : unitary M.Mat) (r x y) :
    duo (wave p u r x) (wave p u r y) =
    r^2 • duo (castProbe M p x 1) (castProbe M p y 1) := by
  rw [duo, duo, ← wave_add, ← cast_add, wave_sq, wave_sq, wave_sq, smul_comm (r^2)]
  rw [← smul_sub, ← smul_sub]; rfl

lemma slotSq_smul (a : ℝ) (x : Plane) : slotSq M (a • p) x = a^2 • slotSq M p x := by
  rw [slotSq, ← wave_one, wave_smul, one_mul, wave_sq]

variable [Fintype ι]

lemma qReal_duo (σ G x y) :
    qReal (M := M) p σ G x y =
      fee p σ G x * fee p σ G y -
      M.a⁻¹ * (M.eval G (duo (castProbe M p x 1) (castProbe M p y 1)) +
        (diag σ (x+y) - diag σ x - diag σ y)/2)^2 := by
  simp only [qReal, fee, slotSq, duo, ← cast_add, map_smul, map_sub, smul_eq_mul]
  ring

lemma qReal_zero (G x y) :
    qReal p 0 G x y = charge G (castProbe M p x 1) (castProbe M p y 1) := by
  simp [qReal_duo, fee, slotSq, diag, form, charge]

end

lemma pastel_sum {ι : Type} [Fintype ι] {f : ι → M.Mat} (hf : ∀ i, Pastel (f i)) :
    Pastel (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Pastel.add) (pastel_zero _) (fun _ _ => hf _)

variable {X : C}

lemma pure_wave (s : Sheet S X) (p) (u : unitary M.Mat) (r x y) :
    Pure s (wave p u r x) (wave p u r y) := by
  intro i
  unfold ModeAlg.mix
  refine pastel_sum fun j => pastel_sum fun k => ?_
  obtain ⟨a,ha⟩ := show Pastel (s.mean i j k) from pastel_sector ..
  simp [wave, castProbe, ha, smul_smul]
  exact ⟨_, rfl⟩

namespace Sleeve

open CategoryTheory.Langlands

variable [Measured C] (l : Sleeve S X)

lemma error_echo (p x y) :
    l.error p x y = l.echo (castProbe M p x 1) (castProbe M p y 1) := by
  simp only [error, sectorCost, qReal_zero, echo_charge]

lemma echo_wave (p u r x y) :
    l.echo (wave p u r x) (wave p u r y) = r^4 * l.error p x y := by
  rw [error_echo, echo, echo, wave_duo, wave_sq, wave_sq, gap_smul, gap_smul]
  unfold slotSq
  ring

lemma error_smul (p) (a : ℝ) (x y) :
    l.error (a • p) x y = a^4 * l.error p x y := by
  rw [error_echo, ← wave_one, ← wave_one, wave_smul, wave_smul, one_mul, echo_wave]

lemma error_zero (x y) : l.error 0 x y = 0 := by
  simpa using l.error_smul 0 0 x y

variable [LengthComplete C] [Abel N] [Measured N] [TensorExact C]

lemma Valid.error_shift {l : Sleeve S X} (h : l.Valid) (L : S.Laws) (p σ x y) :
    l.error p x y = l.sectorCost p σ x y - ∑ i, l.prob i * qReal p σ (l.slope i) x y := by
  let z := (diag σ (x+y) - diag σ x - diag σ y)/2
  rw [error_echo, echo, ← slotSq, ← slotSq, h.gap_add L _ _ (diag σ x) (diag σ y),
    h.gap_add L _ _ z z]
  simp only [sectorCost, qReal_duo, fee, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ M.a⁻¹,
    ← Finset.mul_sum, sq, z]
  ring

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
