module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Universal property of PP generation (statement)

At the level of additive functors into measured categories, these
constructions hide PP systems.
-/

public section

namespace OAI.NumberTheory.Langlands

class GenerationAPI : Prop where
  factor {C E : Ac.{0}} [Abel E] [Measured E] (f : AF C E) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (i : AF C D) (j : AF D E), i.Generates ∧ j.Scales 1 ∧ Nonempty (AI (i.seq j) f)
  lift {C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
      {i : AF C D} (hi : i.Generates) (f : AF C E) {r : ℝ} (hr : 0 ≤ r)
      (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = r * (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales r ∧ Nonempty (AI (i.seq j) f)
  naturals {C D : Ac.{0}} [Abel D] {i : AF C D} (hi : i.Generates)
      (E : Ac.{0}) [Abel E] :
    i.ExtendsNaturals (E := E) AF.Exact

namespace AF.Generates

variable [GenerationAPI] {C D E : Ac.{0}} [Abel D] {i : AF C D}

/-- Fully faithful restriction on exact functors into any abelian category. -/
theorem naturals (hi : i.Generates) (E : Ac.{0}) [Abel E] :
    i.ExtendsNaturals (E := E) AF.Exact :=
  GenerationAPI.naturals hi E

variable [Measured D] [Abel E] [Measured E]

/-- Extend any rank-compatible functor on generators. -/
theorem lift (hi : i.Generates) (f : AF C E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = r * (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales r ∧ Nonempty (AI (i.seq j) f) :=
  GenerationAPI.lift hi f hr hf

theorem lift_one (hi : i.Generates) (f : AF C E)
    (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales 1 ∧ Nonempty (AI (i.seq j) f) :=
  hi.lift f zero_le_one (fun _ _ a => by rw [hf, one_mul])

end AF.Generates
end OAI.NumberTheory.Langlands
