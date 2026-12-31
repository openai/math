module

public import OAI.NumberTheory.Langlands.AF.Rank
public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Universal property of dense PP generation (statement)

At the level of additive functors into measured categories, these
constructions hide PP systems.
-/

public section

namespace OAI.NumberTheory.Langlands

class RankGenerationAPI : Prop where
  completion (C : Ac.{0}) [Abel C] [Measured C] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (i : AF C D), i.RankGenerates ∧ i.Scales 1
  factor {C E : Ac.{0}} [Abel E] [Measured E] [LengthComplete E] (f : AF C E) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (i : AF C D) (j : AF D E), i.RankGenerates ∧ j.Scales 1 ∧ Nonempty (AI (i.seq j) f)
  lift {C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E] [LengthComplete E]
      {i : AF C D} (hi : i.RankGenerates) (f : AF C E) {r : ℝ} (hr : 0 ≤ r)
      (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = r * (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales r ∧ Nonempty (AI (i.seq j) f)
  naturals {C D : Ac.{0}} [Abel D] [Measured D] {i : AF C D} (hi : i.RankGenerates)
      (E : Ac.{0}) [Abel E] [Measured E] :
    i.ExtendsNaturals (E := E) (fun f => ∃ r, f.Scales r)

namespace AF.RankGenerates

variable [RankGenerationAPI] {C D E : Ac.{0}} [Abel D] [Measured D] {i : AF C D}

/-- Fully faithful restriction on scaling functors into any measured category. -/
theorem naturals (hi : i.RankGenerates) (E : Ac.{0}) [Abel E] [Measured E] :
    i.ExtendsNaturals (E := E) (fun f => ∃ r, f.Scales r) :=
  RankGenerationAPI.naturals hi E

variable [Abel E] [Measured E] [LengthComplete E]

/-- Extend any rank-compatible (with subobject-complete target) functor on generators. -/
theorem lift (hi : i.RankGenerates) (f : AF C E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = r * (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales r ∧ Nonempty (AI (i.seq j) f) :=
  RankGenerationAPI.lift hi f hr hf

theorem lift_one (hi : i.RankGenerates) (f : AF C E)
    (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len E).rk (f.map a) = (len D).rk (i.map a)) :
    ∃ j : AF D E, j.Scales 1 ∧ Nonempty (AI (i.seq j) f) :=
  hi.lift f zero_le_one (fun _ _ a => by rw [hf, one_mul])

end AF.RankGenerates
end OAI.NumberTheory.Langlands
