module

public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group
public import Mathlib.MeasureTheory.Measure.Haar.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

/-- Parameter group for principal lattice plus discrete split center. -/
abbrev Latch (K : Type) [Field K] := GL2 K × Multiplicative ℤ

/-- Principal lattice plus discrete split center.
The dial sends `s` to the idèle with `exp s` everywhere infinite and 1 everywhere finite. -/
def wall (K : Type) [Field K] [NumberField K] (s : ℝ) :
    Latch K →* GL2 (Ade K) where
  toFun γ := scalar (Ade.dial K s ^ Multiplicative.toAdd γ.2) * GL2.map Ade.diag γ.1
  map_one' := by simp
  map_mul' γ δ := by
    simp only [Prod.snd_mul, toAdd_mul, zpow_add, map_mul, Prod.fst_mul]
    exact (scalar_commute _ _).mul_mul_mul_comm ..

lemma wall_apply (s : ℝ) (γ : Latch K) :
    wall K s γ = scalar (Ade.dial K s ^ Multiplicative.toAdd γ.2) * GL2.map Ade.diag γ.1 := by
  simp [wall]

lemma wall_main (s : ℝ) (g : GL2 K) : wall K s (g, 1) = GL2.map Ade.diag g := by
  simp [wall_apply]

lemma wall_center (s : ℝ) (j : ℤ) :
    wall K s (1, Multiplicative.ofAdd j) = scalar (Ade.dial K s ^ j) := by
  simp [wall_apply]

@[expose] def Periodic (s : ℝ) (f : G → ℂ) : Prop :=
  ∀ γ x, f (wall K s γ * x) = f x

lemma Periodic.main {f : G → ℂ} (h : Periodic s f) (g : GL2 K) (x : G) :
    f (GL2.map Ade.diag g * x) = f x := by
  rw [← wall_main s g, h]

lemma Periodic.center {f : G → ℂ} (h : Periodic s f) (x : G) :
    f (scalar (Ade.dial K s) * x) = f x := by
  simpa only [wall_center, zpow_one] using h (1, Multiplicative.ofAdd 1) x

lemma periodic_of {f : G → ℂ}
    (h : ∀ (g : GL2 K) x, f (GL2.map Ade.diag g * x) = f x)
    (hc : ∀ x, f (scalar (Ade.dial K s) * x) = f x) :
    Periodic s f := by
  have aux (j : ℤ) (x : G) : f (scalar (Ade.dial K s) ^ j * x) = f x := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_assoc, hc, ih]
    | pred j ih =>
      rw [← hc, ← mul_assoc, ← zpow_one_add, ← add_sub_assoc,
        add_sub_cancel_left, ih]
  intro γ x
  rw [wall_apply, mul_assoc, map_zpow, aux, h]

lemma countableLatch (K : Type) [Field K] [NumberField K] : Countable (Latch K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have inj : Function.Injective (fun g : GL2 K => (g.a, g.b, g.c, g.d)) := by
    intro g h e
    simpa [GL2.ext_iff] using e
  have : Countable (GL2 K) := inj.countable
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  infer_instance

/-- The room measure is a version of Haar on the quotient, lifted to the group. -/
structure RoomSpec (s : ℝ) (μ : Measure G) : Prop where
  light : IsFiniteMeasure μ
  openPos : μ.IsOpenPosMeasure
  unfolds {f : G → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => ∑' γ, f (wall K s γ * x)) μ ∧
    (∫ x, ∑' γ, f (wall K s γ * x) ∂μ) = ∫ x, f x ∂Measure.haar
  right {f : G → ℂ} (hc : Continuous f) (hp : Periodic s f)
    (hb : ∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) (g : G) :
    (∫ x, f (x * g) ∂μ) = ∫ x, f x ∂μ

variable (K)

def room (s : ℝ) : Measure G := Classical.epsilon (RoomSpec s)

lemma room_spec (hex : ∃ μ : Measure G, RoomSpec s μ) :
    RoomSpec s (room K s) := by
  unfold room
  exact Classical.epsilon_spec hex

variable {K}

@[expose] def kernel (s : ℝ) (f : G → ℂ) (x y : G) : ℂ :=
  ∑' γ, f (x⁻¹ * wall K s γ * y)

@[expose] def tr (s : ℝ) (σ : G → G) (f : G → ℂ) : ℂ :=
  ∫ x, kernel s f x (σ x) ∂room K s

variable (K)

/-- Results on the principal lattice with discrete split center.
Use e.g. `(floorAt K hs).siegel` when `hs : 0 < s`. -/
structure FloorAt (s : ℝ) : Prop extends RoomSpec s (room K s) where
  discrete {C : Set G} (hC : IsCompact C) : (wall K s ⁻¹' C).Finite
  injective : Function.Injective (wall K s)
  siegel : ∃ C : Set G, IsCompact C ∧ ∀ x : G,
    ∃ γ, ∃ n : ℕ, ∃ c ∈ C, x = wall K s γ * diagA (Ade.dial K s ^ n) * c
  depart {C : Set (Ade K)} (hC : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, ∀ y : K,
      (Ade.dial K s : Ade K) ^ n * Ade.diag y ∈ C → y = 0

/-- Reduction and room measure interface. -/
class GroundFloor : Prop where
  floorAt (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 0 < s) : FloorAt K s

export GroundFloor (floorAt)

end OAI.NumberTheory.RankCircuits.LT.Kernel
