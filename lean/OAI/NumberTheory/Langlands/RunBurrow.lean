module

public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
public import OAI.NumberTheory.Langlands.Depths.Burrow
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.Right

/-! # Depth operations on whiskered cuts -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Wires.Running

open scoped Ac
open Depths
universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X : N} {d : ℝ}

section
variable (Z : N)

lemma cyl_D (s d : ℝ) (X : N) :
    R.cyl Z (D s (W.eval d X)) = D s (W.eval d (X ⊗ₒ Z)) := by
  rcases le_total s d with h|h
  · rw [← W.down_ker h, ← Mor.pull_bot, cyl_pull_down, cyl_bot, Mor.pull_bot, W.down_ker]
  · have e Y := ((W.killed_eval d Y).mono h).D_eq
    rw [e, e, cyl_bot]

lemma cyl_K (s d : ℝ) (X : N) :
    R.cyl Z (K s (W.eval d X)) = K s (W.eval d (X ⊗ₒ Z)) := by
  rw [K_eval, K_eval, cyl_D]

lemma cyl_burrow (s : ℝ) (p : Sb (W.eval d X)) :
    R.cyl Z (burrow s p) = burrow s (R.cyl Z p) := by
  rw [burrow, burrow, cyl_inf, cyl_K]

lemma cyl_lower (s : ℝ) (p : Sb (W.eval d X)) :
    R.cyl Z (lower s p) = lower s (R.cyl Z p) := by
  obtain ⟨f,rfl⟩ := W.column p
  rw [cyl_range, lower_range, cyl_push, lower_range, cyl_D]
end

section
variable (m : S.Move)

lemma moveSb_D (s d : ℝ) (X : N) :
    R.moveSb m (D s (W.eval d X)) = D s (W.eval d X) := by
  rcases le_total s d with h|h
  · rw [← W.down_ker h, ← Mor.pull_bot, moveSb_pull_down, moveSb_bot, Mor.pull_bot, W.down_ker]
  · have e Y := ((W.killed_eval d Y).mono h).D_eq
    rw [e, moveSb_bot]

lemma moveSb_K (s d : ℝ) (X : N) :
    R.moveSb m (K s (W.eval d X)) = K s (W.eval d X) := by
  rw [K_eval, moveSb_D]

lemma moveSb_burrow (s : ℝ) (p : Sb (W.eval d X)) :
    R.moveSb m (burrow s p) = burrow s (R.moveSb m p) := by
  rw [burrow, burrow, moveSb_inf, moveSb_K]

lemma moveSb_lower (s : ℝ) (p : Sb (W.eval d X)) :
    R.moveSb m (lower s p) = lower s (R.moveSb m p) := by
  obtain ⟨f,rfl⟩ := W.column p
  rw [moveSb_range, lower_range, moveSb_push, lower_range, moveSb_D]
end

omit [Measured C] [ExtensionKit.{u,u}] in
lemma _root_.OAI.NumberTheory.Langlands.Length.profile_scale (ℓ : Length C ℝ) [ℓ.DepthBounded]
    {A B : C} {r : ℝ} (h : ∀ t, ℓ.h A t = ℓ.h B t * r) (s : ℝ) :
    ℓ.profile A s = ℓ.profile B s * r := by
  suffices e : ∀ s : ℝ, 0 ≤ s → ℓ.profile A s = ℓ.profile B s * r by
    rcases le_total 0 s with hs|hs
    · exact e s hs
    rw [ℓ.profile_nonpos_arg _ hs, ℓ.profile_nonpos_arg _ hs, e 0 le_rfl]
  intro t ht
  apply tendsto_nhds_unique (ℓ.tendsto_sec A ht)
  have es : ℓ.sec A t = fun s => ℓ.sec B t s * r := by
    funext u
    rw [Length.sec, Length.sec, h, h]
    ring
  rw [es]
  exact (ℓ.tendsto_sec B ht).mul_const r

lemma profile_cyl (Z : N) (p : Sb (W.eval d X)) (s : ℝ) :
    (len C).profile (R.cyl Z p).obj s = (len C).profile p.obj s * W.rank Z := by
  have := W.depthBounded
  apply Length.profile_scale
  intro t
  rw [← sb_burrow, ← sb_burrow, ← cyl_burrow, sb_cyl]

lemma profile_move (m : S.Move) (p : Sb (W.eval d X)) (s : ℝ) :
    (len C).profile (R.moveSb m p).obj s = (len C).profile p.obj s := by
  have := W.depthBounded
  refine ((len C).profile_scale (r := 1) ?_ s).trans (mul_one _)
  intro t
  rw [mul_one, ← sb_burrow, ← sb_burrow, ← moveSb_burrow, sb_moveSb]

end OAI.NumberTheory.Langlands.Wires.Running
