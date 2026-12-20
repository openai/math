module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Cap

/-!
# Degree inequalities from relaxation
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable (p : P.Pass A a c h)
variable [R.Sound] [∀ i, (W i).Sound]

theorem bias_nonneg : 0 ≤ p.bias := by
  have e := p.relax.lower (BundleFam.cap_bot c)
  rw [a.deg_bot, ← WithBot.coe_zero, WithBot.coe_le_coe] at e
  linarith

omit [R.Sound] [∀ i, (W i).Sound] in
theorem bound {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (h : ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)) (u) :
    a.deg u ≤ ↑(v - p.bias) := by
  apply p.relax.bound
  rintro _ ⟨X,rfl,hx⟩
  exact hx.le hg (h.mono fun _ hi => hi _)

omit [∀ i, (W i).Sound] in
theorem mass_le {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (h : ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)) :
    a.mass + p.bias ≤ v := by
  rw [← le_sub_iff_add_le, ← WithBot.coe_le_coe, ← a.deg_top]
  exact p.bound hg h ⊤

section
variable (ha : ∀ i, (A i).Semistable)
include ha

omit [R.Sound] [∀ i, (W i).Sound] in
private theorem uniform :
    ∀ u, a.deg u ≤ ↑(0 - p.bias) :=
  p.bound s.reads_zero (.of_forall fun i => (ha i).le)

theorem bias_zero : p.bias = 0 := by
  have e := uniform p ha ⊥
  rw [a.deg_bot, ← WithBot.coe_zero, WithBot.coe_le_coe] at e
  linarith [p.bias_nonneg]

include p

theorem neutral {X} (hx : ∀ᶠ i in s.filter, (A i).Neutral (X i)) :
    a.Neutral (c.cut X) :=
  uniform p ha _ |>.trans_eq (by rw [p.bias_zero ha]; simp) |>.antisymm (by
    have e := p.relax.lower ⟨X,rfl,BundleFam.scores_of_deg s.reads_zero hx⟩
    simpa [p.bias_zero ha] using e)

theorem semistable : a.Semistable where
  top := by
    rw [← c.cut_top]
    exact p.neutral ha (.of_forall fun i => (ha i).top)
  le u := by simpa [p.bias_zero ha] using uniform p ha u

end

end PortalFrame.Pass

end OAI.NumberTheory.ShaFiniteness
