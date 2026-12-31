module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-! # Small movements preserve slope bounds -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac

namespace Reed

variable {E : Ac.{0}} [Abel E] {b : Reed E} {g : E → ℝ} {X : E} {N a : ℝ}

def Tilt (b : Reed E) (g : E → ℝ) : Prop :=
  ∀ X, |g X - b.deg X| ≤ b.mass X/2 + 16*b.r X

lemma split (b : Reed E) (X : E) :
    ∃ U : Sb X, b.hi 0 U.obj ∧ b.lo 0 U.quot ∧ b.mass X = b.mass U.obj + b.mass U.quot := by
  obtain ⟨H,L,i,p,h,d,e,m⟩ := b.ok.cut 0 X
  let s := i.range
  let h' := h.monic.iso s.incl_monic s.range_incl.symm
  let l' := s.proj_epic.iso h.epic (s.ker_proj.trans h.exact.range)
  rw [b.ok.mass_iso h', ←b.ok.mass_iso l'] at m
  exact ⟨s, b.ok.hi_epi h'.hom_epic d, b.ok.lo_monoMap l'.hom_monic e, m⟩

lemma Tilt.pay (t : b.Tilt g) (X) :
    ∃ U : Sb X, b.mass X/2 ≤ 17*b.r X + g U.obj - g U.quot := by
  obtain ⟨U,d,e,m⟩ := b.split X
  use U
  linarith only [m, b.ok.hi_mass d, b.ok.lo_mass e, abs_le.mp (t U.obj),
    abs_le.mp (t U.quot), b.r.add U.short]


lemma mass_lo (lo : b.lo 16 X) : b.mass X + b.deg X ≤ 33*b.r X := by
  obtain ⟨U,d,e,m⟩ := b.split X
  have w := b.ok.lo_deg (b.ok.lo_monoMap U.incl_monic lo)
  linarith only [w, m, b.ok.hi_mass d, b.ok.lo_mass e, b.r.nonneg U.quot,
    b.r.add U.short,b.ok.adds U.short]

lemma Tilt.up (t : b.Tilt g) (lo : b.lo 16 X) : g X ≤ 64*b.r X := by
  linarith only [mass_lo lo,b.r.nonneg X,b.nn X,abs_le.mp (t X)]

lemma Tilt.dn (t : b.Tilt g) (n : 0 ≤ N) (hi : b.hi (-N) X) :
    -(64+2*N)*b.r X ≤ g X := by
  obtain ⟨U,d,e,m⟩ := b.split X
  have w := b.ok.hi_deg (b.ok.hi_epi U.proj_epic hi)
  linarith only [w, m, b.ok.hi_mass d, b.ok.lo_mass e,
    b.r.add U.short,b.ok.adds U.short,b.r.nonneg X,b.nn X,abs_le.mp (t X),
    mul_nonneg n (b.r.nonneg U.obj),congrArg (N*·) (b.r.add U.short)]

lemma Tilt.tail (t : b.Tilt g) (ha : b.Soft X a) : -(64*b.r X) - 2*a ≤ g X := by
  have z := ha.mass
  unfold bill at z
  linarith only [z,b.r.nonneg X,b.nn X,abs_le.mp (t X)]

lemma mass_zero (lo : b.lo 16 X) (hi : b.hi (-N) X) (r : b.r X = 0) :
    b.mass X = 0 := by
  have z := b.ok.hi_deg hi
  rw [r] at z
  linarith [mass_lo lo,b.nn X]

end Reed

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
