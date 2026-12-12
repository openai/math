module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Setup
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split

/-!
# Arithmetic packets, tag data

Interfaces for §B.2 of paper 1. A tag is the growing finite-cover datum at
a level `m`; monodromy-stable lifts are on the top quotient only. We isolate
the geometric (interpolation) conditions used by the analytic argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves L Compiler

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- Marked cover at packet level `m`, with top lifts `d` and parameter `b`
for the deformation. -/
structure Tag (C : Core T F) (p : ℕ) [Fact p.Prime] (m : ℕ) where
  A : Cover C.line
  mark : Mark C (p ^ m) A
  d : C.Sheet A → T → ℚ
  b : T → ℚ

namespace Tag

variable {C : Core T F} {p : ℕ} [Fact p.Prime] {m : ℕ} (t : Tag C p m)

structure Fair (H : ℝ) : Prop where
  regular : t.A.Regular
  size : t.A.deg ≤ Real.exp (H * m)
  lifts (s i) : IsLift H 0 (QZ.ofZMod _ (t.mark.top s i)) (t.d s i)
  along {path s s'} : C.Along t.A path s s' → t.d s = t.d s'
  bound : ‖t.b‖ ≤ H
  den (i) : ∃ z : ℤ, (p : ℚ) ^ m * t.b i = z

variable {U : Type} [Fintype U] (W : Warp T U)

def nodes (w : ℕ) (σ : ℂ) : Grid U w × C.Sheet t.A → T → ℂ :=
  fun (g,s) => samplePt C.P (t.d s) (W.grid w t.b σ g)

/-- A partition into batches of good interpolation, using the
amplified deformation. -/
def Good [DecidableEq U] (k : ℕ) (N : ℝ) : Prop :=
  ∃ σ : ℂ, σ ≠ 0 ∧
    (∀ g, ‖W.grid k t.b σ g‖ ≤ Real.exp (m / N)) ∧
    ∃ I : ℕ, t.A.deg = I * k ∧
      ∃ e : Fin I × (Fin k × Grid U k) ≃ Grid U k × C.Sheet t.A,
        ∀ i, Samples.Resolves (k - 1) m (fun j => t.nodes W k σ (e (i,j)))

/-- Terminal thin set, using no amplification. -/
structure Terminal (H : ℝ) (k w : ℕ) (N : ℝ) : Prop where
  bound (g) : ‖W.grid w t.b 1 g‖ ≤ Real.exp (m / N)
  thin : Samples.Thin H k (t.nodes W w 0)
  close (j) : ‖t.nodes W w 1 j - t.nodes W w 0 j‖ ≤ Real.exp (-(m:ℝ) / H)

variable {t W} {H H' : ℝ} {k w : ℕ} {N : ℝ}

lemma Fair.mono (h : t.Fair H) (h' : H ≤ H') : t.Fair H' where
  regular := h.regular
  size := h.size.trans (by gcongr)
  lifts s i := (h.lifts s i).mono h'
  along := h.along
  bound := h.bound.trans h'
  den := h.den

lemma Terminal.mono (h : t.Terminal W H k w N) (hk : 1 ≤ k) (hH : 0 < H)
    (h' : H ≤ H') : t.Terminal W H' k w N where
  bound := h.bound
  thin := h.thin.mono hk hH h'
  close j := (h.close j).trans (by rw [neg_div, neg_div]; gcongr)

lemma Fair.nodes_along (h : t.Fair H) (W : Warp T U) (σ : ℂ) (g : Grid U w)
    {path s s'} (ha : C.Along t.A path s s') :
    t.nodes W w σ (g,s) = t.nodes W w σ (g,s') := by
  simp only [nodes, h.along ha]

end Tag

end OAI.NumberTheory.Transcendence.MumfordTate.B
