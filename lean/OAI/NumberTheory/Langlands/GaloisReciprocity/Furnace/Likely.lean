module

public import OAI.NumberTheory.Langlands.FinLaw.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary selection with two likely events

Each event represented via a nonnegative defect q of expectation
≤ 11 δ⁴, with success when q ≤ 100 δ². Two such events can be
realized simultaneously while limiting a nonnegative charge.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {Ω : Type*} {p : FinLaw Ω} {δ : ℝ}


def Likely (p : FinLaw Ω) (δ : ℝ) (G : Ω → Prop) : Prop :=
  ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ p.expect q ≤ 11 * δ^4 ∧
    ∀ ω, q ω ≤ 100 * δ^2 → G ω

namespace Likely

variable {G H : Ω → Prop}

theorem mono (g : Likely p δ G) (h : ∀ ω, G ω → H ω) : Likely p δ H := by
  obtain ⟨q,n,b,s⟩ := g
  exact ⟨q,n,b,fun ω hw => h ω (s ω hw)⟩

theorem redraw (g : Likely p δ G) (f : Ω → Ω)
    (hf : ∀ r, p.expect (fun ω => r (f ω)) = p.expect r) :
    Likely p δ (fun ω => G (f ω)) := by
  obtain ⟨q,n,b,s⟩ := g
  exact ⟨_,fun ω => n (f ω),(hf q).trans_le b,fun ω => s (f ω)⟩

private theorem normalize {f : Ω → ℝ} {b r : ℝ}
    (hn : ∀ ω, 0 ≤ f ω) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : p.expect f ≤ r * b) :
    ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ p.expect w ≤ r ∧
      ∀ ω ∈ p.support, w ω ≤ 1 → f ω ≤ b := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [mul_zero] at he
    refine ⟨fun _ => 0,fun _ => le_rfl,by simpa, fun ω hw _ => ?_⟩
    exact le_of_not_gt fun pos => he.not_gt
      ((p.expect_pos_iff (fun ω _ => hn ω)).mpr ⟨ω,hw,pos⟩)
  · refine ⟨fun ω => f ω * b⁻¹,fun ω => mul_nonneg (hn ω) (by positivity),?_,?_⟩
    · rw [p.expect_mul_const, ← div_eq_mul_inv]
      exact (div_le_iff₀ hb).mpr he
    · intro ω _
      dsimp only
      rw [← div_eq_mul_inv, div_le_iff₀ hb, one_mul]
      exact id

private theorem weight (g : Likely p δ G) (hd : 0 < δ) (h1 : δ < 1) :
    ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ p.expect w ≤ δ / 8 ∧
      ∀ ω ∈ p.support, w ω ≤ 1 → G ω := by
  obtain ⟨q,n,b,s⟩ := g
  have h : p.expect q ≤ δ/8 * (100 * δ^2) :=
    b.trans (by nlinarith [show 0 ≤ δ^3 by positivity])
  obtain ⟨w,wn,we,wb⟩ := normalize n (by positivity) (by positivity) h
  exact ⟨w,wn,we,fun ω hw h => s ω (wb ω hw h)⟩

theorem select (g : Likely p δ G) (h : Likely p δ H)
    (hd : 0 < δ) (h1 : δ < 1)
    {f : Ω → ℝ} (hn : ∀ ω, 0 ≤ f ω)
    {b : ℝ} (hb : 0 ≤ b) (he : p.expect f ≤ (1 - δ/4) * b) :
    ∃ ω ∈ p.support, G ω ∧ H ω ∧ f ω ≤ b := by
  obtain ⟨u,u0,ue,us⟩ := g.weight hd h1
  obtain ⟨v,v0,ve,vs⟩ := h.weight hd h1
  obtain ⟨w,w0,we,ws⟩ := normalize hn hb (by linarith) he
  obtain ⟨ω,m,le⟩ := p.support.exists_min_image (fun x => u x + v x + w x) p.support_nonempty
  have bnd := p.le_expect le
  rw [p.expect_add, p.expect_add] at bnd
  refine ⟨ω,m,us ω m ?_,vs ω m ?_,ws ω m ?_⟩ <;> linarith [u0 ω, v0 ω, w0 ω]

end Likely
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
