module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift

/-!
# Calibrate

Feed prior MatrixIso.Drift exact prices to Calibrated.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL Spectrum
open Filter Topology
open scoped BigOperators

variable [OperatorBounds] {ι : Type} {b : ChargeScale ι}
  {s : ι → Side} {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}

local notation "C" => PriceSystem.arch b s p
local notation "E" => b.env s p

lemma hall_raw {g : Tube X} (h : Light g) (v : ∀ i, LogSVD (g i).val) :
    fare (hallO C X) g ≤ peak g ∧
    (BoundedFourthMoment (fun i => (v i).pitch) → fare (hallO C X) g = peak g) := by
  let t i := level_stave (v i)
  let w i j := b.t i * (t i).pitch j
  have a : MatrixIso.Admissible b.U X.toFrame w := h.admissible t
  have e : fare (hallO C X) g =
      dist (basePt X.post : Cell E X.post) (run (MatrixIso.dial X.post a) (basePt X.post)) := by
    rw [fare,dist_comm,← Zone.dist_toCell, Zone.toCell_run]
    exact MatrixIso.dist_base_stave (X := Cell E) (A := X.post) (glide g).toDoor _ t a (.of_forall h.floats.mat)
  have k := MatrixIso.phaseInvariant_base (Cell E) X.post
  have l : Tendsto (fun i => 𝔼 j, (w i j)^2) b.U (𝓝 (peak g ^ 2)) :=
    (h.tendsto.pow 2).congr (fun i => drift_sq _ _ _)
  rw [e,← sq_le_sq₀ dist_nonneg h.peak_nonneg, ← sq_eq_sq₀ dist_nonneg h.peak_nonneg]
  refine ⟨k.dist_sq_le a (fun _ he => l.eventually (ge_mem_nhds (lt_add_of_pos_right _ he))),
    fun f => tendsto_nhds_unique (MatrixIso.dialLaw _ k a ?_) l⟩
  simp_rw [w,t,pitch_level]
  exact f

def wave_stave {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℂ) :
    LogSVD (wave d).val where
  pitch i := (d i).re
  left := (wave (fun i => d i - (d i).re)).val
  right := 1
  left_mul := (Uni.wave (f := fun i => d i - (d i).re) (by simp)).2
  right_mul := by simp
  eq_mul := by
    simp [keys, ← Complex.ofReal_exp,Complex.exp_sub]

lemma hall_bend (d : ∀ i, X i → ℂ) (h : Light (bend d)) :
    fare (hallO C X) (bend d) ≤ peak (bend d) ∧
    (BoundedFourthMoment (fun i j => (d i j).re) → fare (hallO C X) (bend d) = peak (bend d)) :=
  hall_raw h fun i => wave_stave (d i)

instance : Calibrated (Hall C) where
  point _ := ⟨_,hall_bend⟩

variable [Stabilize.{1,1}] {M : Mask (Safe b.arch)}

instance : Calibrated (AuxiliaryCompletion C M) where
  point X := by
    refine ⟨AuxiliaryCompletion.put M (hallO C X),fun d h => ?_⟩
    rw [fare, ← AuxiliaryCompletion.put_run («C» := C), AuxiliaryCompletion.dist_put («C» := C)]
    exact hall_bend d h

instance : Calibrated (Dome C M) where
  point X := by
    refine ⟨Dome.o C M X,fun d h => ?_⟩
    rw [fare,← CoreState.dist_val, CoreState.val_run,
      show (Dome.o C M X).val = AuxiliaryCompletion.put M (hallO C X) from rfl,
      ← AuxiliaryCompletion.put_run («C» := C), AuxiliaryCompletion.dist_put («C» := C)]
    exact hall_bend d h

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
