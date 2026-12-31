module

public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.Price.RankDef
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Sine rank as cohomology rank -/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}} (P : Price C) (p : ℝ)

lemma sine_H (X : C) : P.sine p (P.H p X) = P.r p X := P.sine_apply ..

lemma sine_eq_r (X : P.heart p) : P.sine p X = P.r p X.1 := by
  rw [(P.sine p).iso (P.Hiso p X), P.sine_H]

lemma sine_rk_Hmap {X Y : C} (f : X ⟶ Y) :
    (P.sine p).rk (P.Hmap p f) = P.rk p f := by
  obtain ⟨_, a, b, e, ⟨_,_,t,l⟩, ⟨_,_,u,r⟩⟩ := P.factor p f
  rw [← e, P.rk_epi_mono (P.rk_epi_of_high t l) (P.rk_mono_of_low u r),
    P.Hmap_comp, (P.sine p).rk_epic_seq (P.Hmap_epic p t l),
    (P.sine p).rk_monic (P.Hmap_monic p u r), P.sine_H]

lemma sine_rk {X Y : P.heart p} (f : Mor X Y) :
    (P.sine p).rk f = P.rk p f.unheart := by
  rw [← (P.sine p).rk_seq_monic f (P.Hiso p Y).hom_isIso.monic,
    P.Hiso_nat, (P.sine p).rk_epic_seq (P.Hiso p X).hom_isIso.epic, P.sine_rk_Hmap]

end OAI.NumberTheory.Langlands.Price
