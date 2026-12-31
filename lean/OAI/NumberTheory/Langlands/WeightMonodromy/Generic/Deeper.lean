module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Seed

/-!
# Coset polarity criterion

To also target the independent-looking supporting theorem on generic
divisibility on a monodromy component, we use an extension by zero, and
an orbit test in a finite quotient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter _root_.NumberField Submodule

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Conjugacy-orbit test in a quotient. -/
def Hit {G : Type} [Group G] [TopologicalSpace G] (H : OpenSubgroup G) (a g : G) : Prop :=
  ∃ x, (x*g*x⁻¹)*a⁻¹ ∈ H

/-- Divisibility at a positive exponent. -/
def Positive (k : ℕ) (c : FinPlace F → 𝓞 E) (v : FinPlace F) : Prop :=
  IsIntegral ℤ ((c v : E) / (v.p.val : E)^k)

/-- Solid on an orbit. -/
def Dyed (H : OpenSubgroup (AbsGal F)) (a : AbsGal F) (P : FinPlace F → Prop) : Prop :=
  ∃ b : Bool, ∀ᶠ v in powerSavingPlaces F, Hit H a v.aFrob → (P v ↔ b)

structure Paint {u : FinPlace E} (R : Rows (AbsGal F) u.Comp)
    (c : FinPlace F → 𝓞 E)
    (H : OpenSubgroup (AbsGal F)) (a : AbsGal F) : Prop where
  normal : H.toSubgroup.Normal
  stable : StableOn R H
  finite : R.rep.FinitelyRamified
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ v in degreeOne F,
    algebraMap E u.Comp (c v : E) = R.coeff v.aFrob ∧
    house (c v : E) ≤ (v.q : ℝ)^B
  supported : ∀ᶠ v in degreeOne F, ¬ Hit H a v.aFrob → c v = 0

class DeepAPI : Prop where
  polarity {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {u : FinPlace E} {R : Rows (AbsGal F) u.Comp} {c : FinPlace F → 𝓞 E}
      {H : OpenSubgroup (AbsGal F)} {a : AbsGal F} {k : ℕ} :
    Paint R c H a → 0 < k → Dyed H a (Positive k c)

/-- Original seed criterion follows. -/
theorem DeepAPI.solidInk [DeepAPI] (F : Type) [Field F] [NumberField F] :
    SolidInk F := by
  intro E _ _ u R c h
  have hit (g : AbsGal F) : Hit ⊤ 1 g := ⟨1,trivial⟩
  have paint : Paint R c ⊤ 1 := {
    normal := by change Subgroup.Normal ⊤; infer_instance
    stable := fun J _ => (h.spans J).trans (h.spans ⊤).symm
    finite := h.finite
    growth := h.growth
    supported := Eventually.of_forall fun v hn => (hn (hit _)).elim
  }
  obtain ⟨b,hb⟩ := DeepAPI.polarity paint Nat.one_pos
  exact ⟨b,eventually_powerSavingPlaces_iff.mp
    (hb.mono fun v hv => by simpa [Positive,Plus] using hv (hit _))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
