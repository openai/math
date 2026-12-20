module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor
public import OAI.NumberTheory.RankCircuits.LT.Holo.Ade
public import OAI.NumberTheory.RankCircuits.LT.Amp.Measure

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

/-- Parabolic killer. Continuous functions invariant by
adelic upper unipotents, principal diagonals, and the discrete split center
lie in the kernel. -/
@[expose] def Kills (s : ℝ) (D : Amp G) : Prop :=
  ∀ f : G → ℂ, Continuous f →
    (∀ t x, f (upper t * x) = f x) →
    (∀ u x, f (diagA (Ade.diagU u) * x) = f x) →
    (∀ u x, f (scalar (Ade.diagU u) * x) = f x) →
    (∀ x, f (scalar (Ade.dial K s) * x) = f x) →
    D.act f = 0

/-- Records the spectral side of a kernel trace.
For parabolic killer `D`, knobs `S`, and high even power `N`.
-/
structure Tape (s : ℝ) (σ : G → G) (D : Amp G) (S : Set (Amp G)) (N : ℕ) where
  /-- Trace as linear functional. -/
  τ : Amp G →ₗ[ℂ] ℂ
  read {B : Amp G} {φ : G → ℂ} (h : (B * D ^ N).Has φ) :
    τ B = tr s σ φ
  cyclic {A : Amp G} (hc : Commute A D) (hσ : A.push σ = A) (B : Amp G) :
    τ (A * B) = τ (B * A)

  /-- States. -/
  I : Type
  v : I → G → ℂ
  /-- `D` response. -/
  t : I → ℂ
  /-- Twining factor. -/
  ξ : I → ℂ

  cont (i) : Continuous (v i)
  bounded (i) : ∃ b : ℝ, ∀ x, ‖v i x‖ ≤ b
  periodic (i) : Periodic s (v i)
  cusp (i) : Cuspidal (v i)
  nonzero (i) : v i ≠ 0
  separate {i j} {c : ℂ} (h : v i = c • v j) : i = j
  tone (i) : D.act (v i) = t i • v i
  tone_ne (i) : t i ≠ 0
  eigen {A : Amp G} (hA : A ∈ S) (i) :
    ∃ b : ℂ, A.act (v i) = b • v i ∧ (star A).act (v i) = star b • v i
  fixed {i} (h : ∀ x, v i (σ x) = v i x) : ξ i = 1

  /-- All nonzero eigendata occur among states. -/
  covers {f : G → ℂ} {u : ℂ} (hc : Continuous f) (hb : ∃ b : ℝ, ∀ x, ‖f x‖ ≤ b)
    (hp : Periodic s f) (hne : f ≠ 0) (he : D.act f = u • f) (hu : u ≠ 0) :
    ∃ i, t i = u ∧ ∀ A ∈ S, ∀ b : ℂ, A.act f = b • f → A.act (v i) = b • v i

  /-- Trace expansion when the states diagonalize the test. -/
  plays {B : Amp G} {b : I → ℂ} (h : ∀ i, B.act (v i) = b i • v i) :
    HasSum (fun i => ξ i * t i ^ N * b i) (τ B)

variable {σ : GL2 (Ade K) → GL2 (Ade K)} {D : Amp (GL2 (Ade K))} {S : Set (Amp (GL2 (Ade K)))} {N : ℕ}

lemma Tape.summable (w : Tape s σ D S N) :
    Summable (fun i : w.I => w.ξ i * w.t i ^ N) := by
  have h := w.plays (B := 1) (b := fun _ => 1) (fun i => by rw [Amp.one_act (w.cont i), one_smul])
  simpa using h.summable

lemma response_bound (A : Amp G) :
    ∃ C : ℝ, ∀ f : G → ℂ, Continuous f → (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
      f ≠ 0 → ∀ a : ℂ, A.act f = a • f → ‖a‖ ≤ C := by
  obtain ⟨C, B, -, h⟩ := A.bounded
  refine ⟨C, ?_⟩
  rintro f hc ⟨b, hb⟩ hn a he
  let m := ⨆ x, ‖f x‖
  have hm x : ‖f x‖ ≤ m := le_ciSup (f := fun x => ‖f x‖) ⟨b, by rintro _ ⟨y, rfl⟩; exact hb y⟩ x
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := Function.ne_iff.mp hn
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hx) (hm x)
  by_cases ha : a = 0
  · simpa [ha] using h.nonneg
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm ‖a‖, ← le_div_iff₀ (norm_pos_iff.mpr ha)]
  refine ciSup_le fun y => ?_
  rw [le_div_iff₀' (norm_pos_iff.mpr ha), ← norm_smul, ← Pi.smul_apply, ← he]
  exact h.le (by fun_prop) hp.le (fun _ _ => hm _)

end OAI.NumberTheory.RankCircuits.LT.Kernel
