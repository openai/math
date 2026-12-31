module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean

/-!
# Piecewise-linear functions of a price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


variable {X : Type}

inductive PL (p : X → ℝ) : (X → ℝ) → Prop
  | price : PL p p
  | const (c : ℝ) : PL p (fun _ => c)
  | smul (c : ℝ) {f} : PL p f → PL p (c • f)
  | add {f g} : PL p f → PL p g → PL p (f + g)
  | sup {f g} : PL p f → PL p g → PL p (f ⊔ g)
  | inf {f g} : PL p f → PL p g → PL p (f ⊓ g)

namespace PL

variable {p f g : X → ℝ}

theorem zero : PL p 0 := .const 0

theorem neg (h : PL p f) : PL p (-f) := by simpa using h.smul (-1)

theorem sub (h : PL p f) (k : PL p g) : PL p (f-g) := h.add k.neg

theorem factor (h : PL p f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ f = fun x => g (p x) := by
  induction h with
  | price => exact ⟨id,continuous_id,rfl⟩
  | const c => exact ⟨fun _ => c,continuous_const,rfl⟩
  | smul c _ ih =>
    obtain ⟨g,h,rfl⟩ := ih
    exact ⟨_, h.const_mul c, rfl⟩
  | add _ _ ih ij =>
    obtain ⟨g,h,rfl⟩ := ih
    obtain ⟨k,t,rfl⟩ := ij
    exact ⟨_, h.add t, rfl⟩
  | sup _ _ ih ij =>
    obtain ⟨g,h,rfl⟩ := ih
    obtain ⟨k,t,rfl⟩ := ij
    exact ⟨_, h.max t, rfl⟩
  | inf _ _ ih ij =>
    obtain ⟨g,h,rfl⟩ := ih
    obtain ⟨k,t,rfl⟩ := ij
    exact ⟨_, h.min t, rfl⟩

theorem continuous [TopologicalSpace X] (h : PL p f) (hp : Continuous p) :
    Continuous f := by
  obtain ⟨g,cg,rfl⟩ := h.factor
  exact cg.comp hp

end PL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
