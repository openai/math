module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Convolution
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost

/-!
# Stitching estimates

For passing between block and whole-tensor conventions.
Use Kronecker products and finite summation (including cheap
single-unit blocks / `Matrix.l2_opNorm_single` as e.g. in
PadicSchanuel.HeightBounds.FourierBlocks; compare also Shared ProdSwap).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Arith Real
open scoped Kronecker

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type}
variable [Fintype Q] [Fintype C] [Nonempty C]

private theorem stitch_sum [Semiring K] [DecidableEq Q] [DecidableEq C]
    (B : Q → C → Matrix M.port M.port K) (hy : Y.Nonempty) :
    stitch M Y B =
      ∑ p : Q × C, Matrix.single p.1 (fun _ => p.2) 1 ⊗ₖ B p.1 p.2 := by
  ext ⟨i,x⟩ ⟨f,y⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp [Matrix.single, ite_and, ite_mul]
  by_cases h : ∃ c, f = fun _ => c
  · obtain ⟨c,rfl⟩ := h
    rw [stitch_sync _ _ _ hy]
    let : Nonempty (↥Y) := hy.to_subtype
    simp [funext_iff]
  · push Not at h
    rw [stitch_off _ _ _ _ _ h]
    simp [fun c => (h c).symm]

variable [Field K] {B : Q → C → Matrix M.port M.port (Puiseux J K)}
variable {m : J → ℤ}

omit [Fintype Q] in
theorem pole_stitch (hy : Y.Nonempty) :
    Pole m (stitch M Y B) ↔ ∀ i c, Pole m (B i c) := by
  simp only [pole_iff]
  constructor
  · intro h i c x y
    simpa only [stitch_sync _ _ _ hy] using h (i,x) ((fun _ => c),y)
  · rintro h ⟨i,x⟩ ⟨f,y⟩
    by_cases a : ∃ c, f = fun _ => c
    · obtain ⟨c,rfl⟩ := a
      rw [stitch_sync _ _ _ hy]
      exact h i c x y
    · push Not at a; rw [stitch_off _ _ _ _ _ a]; simp

variable [Fintype J] {e : J → ℕ+} {v : Option Nat.Primes}
variable {σ : K →+* completedAt v} {b : ℝ} {h : J → ℝ}

theorem bulk_stitch (hy : Y.Nonempty)
    (hb : ∀ i c, Bulk e m v σ b h (B i c)) {d : ℝ}
    (ha : v = none → Fintype.card (Q × C) * (exp b : ℝ) ≤ exp d)
    (hp : v ≠ none → b ≤ d) :
    Bulk e m v σ d h (stitch M Y B) := by
  classical
  rw [stitch_sum _ hy]
  refine bulk_sum (fun p _ => ?_) ha hp
  simpa only [zero_add] using
    (quote_single p.1 (fun _ : Y => p.2)).bulk.kron (hb p.1 p.2)

theorem coeff_stitch (hy : Y.Nonempty) (j)
    (hb : ∀ i c, opNorm v ((coeffM (B i c) j).map σ) ≤ exp b) {d : ℝ}
    (ha : v = none → Fintype.card (Q × C) * (exp b : ℝ) ≤ exp d)
    (hp : v ≠ none → b ≤ d) :
    opNorm v ((coeffM (stitch M Y B) j).map σ) ≤ exp d := by
  let B' (i : Q) (c : C) : Matrix M.port M.port (Puiseux J K) :=
    (coeffM (B i c) j).map HahnSeries.C
  have eq : coeffM (stitch M Y B) j = coeffM (stitch M Y B') 0 := by
    ext ⟨i,x⟩ ⟨f,y⟩
    simp only [coeffM]
    by_cases a : ∃ c, f = fun _ => c
    · obtain ⟨c,rfl⟩ := a
      simp [stitch_sync _ _ _ hy,B',coeffM]
    · push Not at a
      simp [stitch_off M Y _ _ (f,y) a]
  rw [eq]
  have z : Bulk 1 0 v σ d 0 (stitch M Y B') :=
    bulk_stitch hy (fun i c => bulk_C (hb i c)) ha hp
  simpa using z.guard 0

theorem guard_stitch (hy : Y.Nonempty)
    (hb : ∀ i c, Guard e m v σ b h (B i c)) {d : ℝ}
    (ha : v = none → Fintype.card (Q × C) * (exp b : ℝ) ≤ exp d)
    (hp : v ≠ none → b ≤ d) :
    Guard e m v σ d h (stitch M Y B) := by
  intro j
  refine coeff_stitch hy j (fun i c => hb i c j) (fun hv => ?_) (fun hv => by gcongr; exact hp hv)
  rw [exp_add, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha hv) (exp_pos _).le

theorem Guard.of_stitch (hy : Y.Nonempty)
    (hg : Guard e m v σ b h (stitch M Y B)) (i c) :
    Guard e m v σ b h (B i c) := by
  intro j
  let f (x : M.port) := (i,x)
  let g (y : M.port) : (bands M Y C).port := (fun _ => c,y)
  have eq : (coeffM (B i c) j).map σ =
      ((coeffM (stitch M Y B) j).map σ).submatrix f g := by
    ext x y
    simp [coeffM,f,g,stitch_sync _ _ _ hy]
  rw [eq]
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj h).2
  have hg' : Function.Injective g := fun _ _ h => (Prod.mk.inj h).2
  exact (opNorm_submatrix _ _ hf hg').trans (hg _)

variable [NumberField K]

theorem GrowthBudget.Holds.of_stitch {s : GrowthBudget K e} (hy : Y.Nonempty)
    (hg : s.Holds (stitch M Y B)) (i c) : s.Holds (B i c) :=
  ⟨(pole_stitch hy).mp hg.1 i c, fun _ _ => (hg.2 _ _).of_stitch hy i c⟩

theorem GrowthBudget.Full.stitch {s t : GrowthBudget K e} (hy : Y.Nonempty)
    (hb : ∀ i c, s.Full (B i c))
    (hm : t.m = s.m) (hh : t.h = s.h)
    (ha : ∀ σ, Fintype.card (Q × C) * exp (s.b none σ) ≤ exp (t.b none σ))
    (hp : ∀ v, v ≠ none → s.b v ≤ t.b v) :
    t.Full (stitch M Y B) := by
  constructor
  · rw [hm]
    exact (pole_stitch hy).mpr (fun i c => (hb i c).1)
  · intro v σ
    rw [hm,hh]
    exact bulk_stitch hy (fun i c => (hb i c).2 v σ)
      (by rintro rfl; exact ha _) (fun hv => hp v hv _)

section
omit [Fintype Q] [NumberField K]
variable {W : Type*} [NormedField W] {ϕ : K →+* W} {z : J → W}

theorem absoluteM_stitch (hy : Y.Nonempty) :
    AbsoluteM ϕ z (stitch M Y B) ↔ ∀ i c, AbsoluteM ϕ z (B i c) := by
  constructor
  · intro h i c x y
    simpa only [stitch_sync _ _ _ hy] using h (i,x) ((fun _ => c),y)
  · rintro h ⟨i,x⟩ ⟨f,y⟩
    by_cases a : ∃ c, f = fun _ => c
    · obtain ⟨c,rfl⟩ := a
      rw [stitch_sync _ _ _ hy]
      exact h ..
    · push Not at a
      rw [stitch_off _ _ _ _ _ a]
      exact absolute_zero

-- W : Type for stitch
theorem evalM_stitch {F : Type} [NormedField F] (hy : Y.Nonempty) (ϕ : K →+* F) (z : J → F) :
    evalM ϕ z (stitch M Y B) = stitch M Y (fun i c => evalM ϕ z (B i c)) := by
  ext ⟨i,x⟩ ⟨f,y⟩
  change eval _ _ (stitch ..) = _
  by_cases a : ∃ c, f = fun _ => c
  · obtain ⟨c,rfl⟩ := a
    rw [stitch_sync _ _ _ hy, stitch_sync _ _ _ hy]
    rfl
  · push Not at a
    rw [stitch_off _ _ _ _ _ a, stitch_off _ _ _ _ _ a,eval_zero]

end

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
