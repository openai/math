module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateAmplification
import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic

/-!
# Amplified gates on and off the circle

Compatibility with the coefficient budgets and with the estimates
on individual archimedean evaluations.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch

open OAI.NumberTheory.Transcendence.Schanuel Presentation Window VolumeComparison Puiseux Pump Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {K Y : Type} [Field K] [DecidableEq Y] [Fintype Y]
variable (a : PrescribedBranch K) (ha : FourierAmplification)
variable (n : ℕ) [NeZero n]

lemma beacon_one : a.beacon ha n (1 : Air Bool K Y) = 1 :=
  Units.ext (ha K Y a.ζ n a.d a.prim).one

lemma beacon_inv (g : Air Bool K Y) :
    a.beacon ha n g⁻¹ = (a.beacon ha n g)⁻¹ := rfl

lemma beacon_carries [NumberField K] {s : GrowthBudget K a.e} {g : Air Bool K Y}
    (h : s.Carries g) : s.Carries (a.beacon ha n g) := by
  have c := ha K Y a.ζ n a.d a.prim
  exact ⟨⟨c.pole h.1.pole, fun _ _ => c.bulk (h.1.bulk ..)⟩,
    ⟨c.pole h.2.pole, fun _ _ => c.bulk (h.2.bulk ..)⟩⟩

lemma beacon_abs (p : Port Bool K .arch) {g : Air Bool K Y} (h : p.Absolute g.val) :
    p.Absolute (a.beacon ha n g).val :=
  ((ha K Y a.ζ n a.d a.prim).abs h).1

variable (p : Port Bool K .arch)

abbrev offset (l : Fin n) (j : Fin a.d) : Port Bool K .arch :=
  ⟨p.σ, Pump.read (p.σ a.ζ) p.z l j⟩

lemma beacon_eval {g : Air Bool K Y} (h : p.Absolute g.val) :
    p.evalM (a.beacon ha n g).val =
      prism (fun l j => (a.offset n p l j).evalM g.val) :=
  (ha K Y a.ζ n a.d a.prim).eval h

lemma beacon_unitDet {g : Air Bool K Y} (h : p.Absolute g.val)
    (hd : ∀ l j, ‖((a.offset n p l j).evalM g.val).det‖ = 1) :
    ‖(p.evalM (a.beacon ha n g).val).det‖ = 1 := by
  rw [beacon_eval _ _ _ _ h]
  exact (ha K Y a.ζ n a.d a.prim).norm_det _ hd

lemma beacon_cost {g : Air Bool K Y} (h : p.Absolute g.val)
    {x : ℝ} (hx : 0 ≤ x) (hc : ∀ l j, ‖(a.offset n p l j).evalM g.val‖ ≤ x) :
    ‖p.evalM (a.beacon ha n g).val‖ ≤ x := by
  rw [beacon_eval _ _ _ _ h]
  refine (Winding.spin_norm_le ..).trans ((pi_norm_le_iff_of_nonneg hx).mpr fun l => ?_)
  rw [OAI.Analysis.MatrixNorm.l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg hx).mpr (hc _)

lemma beacon_metered {g : Air Bool K Y} (h : p.Absolute g.val)
    {t c : ℝ} (hc : ∀ l j, (a.offset n p l j).Metered t c g.val) :
    p.Metered t c (a.beacon ha n g).val :=
  ⟨⟨a.beacon_abs ha n p h, .top⟩,
    ValuationType.on_arch.mpr (a.beacon_cost ha n p h (Real.exp_pos _).le
      fun _ _ => ValuationType.on_arch.mp (hc ..).cost)⟩

variable (σ : K →+* ℂ)

omit [NeZero n] in
lemma offset_port (θ : Spin) (l : Fin n) (j : Fin a.d) :
    a.offset n (a.port σ θ) l j =
      a.port σ (θ * bead (a.omega σ) l j) := by
  refine congrArg (Port.mk _) ?_
  change Pump.read (σ a.ζ) (tint a.e a.S θ) l j = tint a.e a.S _
  funext t
  cases t <;> simp [Pump.read, tint, bead, omega, mul_assoc]
  exact Or.inl rfl

variable {a σ} {g : Air Bool K Y} {t c : ℝ}

lemma Sturdy.beacon (h : a.Sturdy σ t c g) :
    a.Sturdy σ t c (a.beacon ha n g) := by
  intro θ
  have h' := (h θ).1
  refine ⟨⟨a.beacon_metered ha n _ h'.1.abs fun l j => ?_,
    a.beacon_metered ha n _ (g := g⁻¹) h'.2.abs fun l j => ?_⟩,
    a.beacon_unitDet ha n _ h'.1.abs fun l j => ?_⟩
  · rw [offset_port]; exact (h _).1.1
  · rw [offset_port]; exact (h _).1.2
  · rw [offset_port]; exact (h _).2

variable {ι : Type} (w : Board ι) {X : Reg ι} {v : Fleet Bool K X}

lemma amp_eval (θ : Spin) (i : ι) (h : (a.port σ θ).Absolute (v i).val) :
    (a.port σ θ).evalM (a.amp ha w v i).val =
      prism (fun l j => (a.port σ (a.ang w (a.omega σ) θ i l j)).evalM (v i).val) := by
  rw [amp, beacon_eval _ _ _ _ h]
  refine congrArg prism (funext fun l => funext fun j => ?_)
  rw [offset_port]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
