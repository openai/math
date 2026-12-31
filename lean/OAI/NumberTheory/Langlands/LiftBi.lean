module

public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.NaturalBi
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AI.AIRank
import Mathlib.Tactic.Choose

/-! Extend bifunctors from rank-generators, with scaling on rays. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable [RankGenerationAPI] {C D A E U : Ac.{0}}
  [Abel D] [Measured D] [Abel E] [Measured E] [Abel U] [Measured U]

namespace BiAF

def RightScaling (F : BiAF D A E) : Prop :=
  ∀ a, ∃ r, (F.right a).Scales r

omit [RankGenerationAPI] in
theorem RightScaling.post {F : BiAF D A U} (hF : F.RightScaling)
    {j : AF U E} {r} (hj : j.Scales r) : (F.post j).RightScaling := by
  intro a
  obtain ⟨s, hs⟩ := hF a
  exact ⟨s*r, hs.seq hj⟩

end BiAF

namespace AF.RankGenerates

variable {i : AF C D}

theorem lift_bi [LengthComplete E] (hi : i.RankGenerates)
    (F : BiAF C A E) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (h : ∀ a ⦃X Y⦄ (f : Mor X Y),
      (len E).rk (F.map f (aid a)) = r a * (len D).rk (i.map f)) :
    ∃ G : BiAF D A E, (∀ a, (G.right a).Scales (r a)) ∧
      Nonempty (BiAI (G.pre i (id A)) F) :=
  (hi.naturals E).lift_bi F (fun a g => g.Scales (r a)) (fun _ _ ha => ⟨_, ha⟩)
    (fun a => hi.lift (F.right a) (hr a) (h a))

theorem lift_bi_iso (hi : i.RankGenerates) {F G : BiAF D A E}
    (hF : F.RightScaling) (hG : G.RightScaling)
    (e : BiAI (F.pre i (id A)) (G.pre i (id A))) :
    ∃ k : BiAI F G, ∀ X a, k.app (i X) a = e.app X a :=
  (hi.naturals E).lift_bi_iso hF hG e

/-- If a right-scaling bifunctor `G` factors through `U` on generators,
extend that factorization. -/
theorem descend_bi [LengthComplete U] (hi : i.RankGenerates)
    {j : AF U E} (hj : j.Scales 1) {F : BiAF C A U}
    {G : BiAF D A E} (hG : G.RightScaling)
    (e : BiAI (F.post j) (G.pre i (id A))) :
    ∃ H : BiAF D A U, H.RightScaling ∧
      ∃ (d : BiAI (H.pre i (id A)) F) (k : BiAI (H.post j) G),
      ∀ X a, k.app (i X) a = (j.iso (d.app X a)).trans (e.app X a) := by
  choose r hr using fun a => hG a
  have step (a) {X Y} (f : Mor X Y) :
      (len U).rk (F.map f (aid a)) = r a * (len D).rk (i.map f) := by
    rw [← hj.rk_eq]
    exact ((e.right a).rk_eq f).trans ((hr a).rk_mul (i.map f))
  obtain ⟨H, h, ⟨d⟩⟩ := hi.lift_bi F r (fun a => (hr a).nonneg) step
  have hH : H.RightScaling := fun a => ⟨_, h a⟩
  exact ⟨H, hH, d, hi.lift_bi_iso (hH.post hj) hG ((d.post j).trans e)⟩

end AF.RankGenerates
end OAI.NumberTheory.Langlands
