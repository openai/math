module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Defs
public import OAI.NumberTheory.Transcendence.Arcs.T.Cone

/-!
# Marked period presentations

Comparator specifications tying the cone interface of Arcs.T to actual surfaces.
The theorem includes *construction* of a presentation (when `Raw B` is inhabited),
not a hypothesis about the surface.

* `Realization B C` identifies the cone, topology and actions, periods and AGY norm.
* The change-of-marking group Γ is the action on relative cohomology of
  profile-preserving homeomorphisms. Thus `Raw` modulo all changes of marking
  gives the ordinary moduli problem without labels. The subgroup for labels
  plus absolute homology level n is also specified (n=1: labels).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open OAI.NumberTheory.Transcendence.SL2 Topology Matrix
open Curves (πpath)

/-- Absolute homology level n + labels. Dual integral (cohomology) convention:
label points individually, act trivially mod n on absolute integral loop characters. -/
def Remark.Level {B : Profile} (e : Remark B) (n : ℕ) : Prop :=
  ∀ x ∈ B.marks, ∃ h : x = e x, ∀ c : πpath x x → ℤ,
    (∀ p q, c (p.trans q) = c p + c q) →
    ∀ p, (n : ℤ) ∣ c ((e.path p).cast h h) - c p

/-- Integral coordinates for relative cohomology. -/
structure Frame (B : Profile) (ι : Type) [Fintype ι] where
  read : Period B ℂ ≃ (ι → ℂ)
  sample (i : ι) :
    ∃ (x y : B.X) (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
      ∀ v, read v i = v.ev hx hy p
  expand ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) :
    ∃ a : ι → ℤ, ∀ v : Period B ℂ, v.ev hx hy p = ∑ i, (a i : ℂ) * read v i

structure Realization (B : Profile) (C : T.Cone) where
  frame : Frame B C.ι
  act : Remark B →* C.Γ
  act_surjective : Function.Surjective act
  ker (e) : act e = 1 ↔ e.Neutral
  level (n : ℕ) (hn : 0 < n) :
    ∃ L : Subgroup C.Γ, L.FiniteIndex ∧ ∀ e, act e ∈ L ↔ e.Level n
  rho (e v) ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) :
    (frame.read.symm (C.ρ (act e) *ᵥ frame.read v)).ev
      (e.marks hx) (e.marks hy) (e.path p) = v.ev hx hy p

  q : Raw B → C.X
  q_surjective : Function.Surjective q
  remark (α β : Raw B) (γ : C.Γ) :
    γ • q α = q β ↔ ∃ e, act e = γ ∧ e.Sends α β
  topology (α : Raw B) :
    (𝓝 (q α)).HasBasis (0 < ·) (fun ε : ℝ => q '' {β | α.Close β ε})

  period (α : Raw B) : C.p (q α) = frame.read α.period
  area (α : Raw B) : C.area (q α) = α.area
  volume (α : Raw B) (μ) : α.AreaMeasure μ ↔ μ = α.vol
  AGY (α : Raw B) (v : Period B ℂ) :
    IsLUB {r | ∃ (x y : B.X) (p : Path x y) (h : α.Saddle p),
            r = ‖v.ev h.source h.target (.mk p)‖ / ‖α.c.ev (.mk p)‖}
          (C.N (q α) (frame.read v))

  SL (α) (g : G) : ∃ β, q β = g • q α ∧
    ∀ ⦃x y⦄ (p : πpath x y), β.c.ev p = SL2.act g (α.c.ev p)
  radius (α) (r : {x : ℝ // 0 < x}) : ∃ β, q β = r • q α ∧
    ∀ ⦃x y⦄ (p : πpath x y), β.c.ev p = (r : ℝ) • α.c.ev p
  send (α) (e : Remark B) : ∃ β, e.Sends α β

end OAI.NumberTheory.Transcendence.Arcs.Surface
