module

public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# Recut fares

The ratio of units at a fixed deck, uniformly over marks.
-/

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply
variable {I : Type} {S : Theme I} {U : UFrame I}

namespace Theme.Patch

/-- Rate independent of deck. -/
structure Fare (A B : S.Patch) (U : UFrame I) (F : Face) (r : ℝ) : Prop where
  pos : 0 < r
  rate (d : Deck U) : Rate U F d.kit (A.deckScale d) (B.deckScale d) r

variable {A B : S.Patch}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {s t : I → Schedule c} {q : Fuel} {p : ℕ → ℝ} {F : Face}

lemma fare (a : A.Fueled U q s) (b : B.Fueled U q t)
    (P : Schedule.Quotients s (.id U) t F p) :
    A.Fare B U F (∏ i ∈ F.slots, p i) where
  pos := Finset.prod_pos P.pos
  rate d m hm := by
    let X (i : I) (j : ℕ) := (s i).pixel (j,(m i).name j) / (t i).pixel (j,(m i).name j)
    have lim (j : ℕ) (hj : j ∈ F.slots) : Tendsto (fun i => X i j) U.f (𝓝 (p j)) := by
      intro V hv
      have u : ∀ᶠ i in U.f, ∀ k ∈ F, (k.1 = j) →
          (s i).pixel k / (t i).pixel k ∈ V := by
        rw [eventually_all_finset]
        intro k hk
        by_cases e : k.1 = j
        · subst j
          exact ((P.lim k hk).eventually hv).mono fun _ h _ => h
        · exact .of_forall fun _ e' => False.elim (e e')
      change ∀ᶠ i in U.f, X i j ∈ V
      filter_upwards [u, hm] with i ui h
      exact ui _ (h.1.2.2.2 _ (Finset.mem_image_of_mem (m i).token
        (h.1.1.symm ▸ hj)) _ _ rfl) rfl
    refine (tendsto_finsetProd _ lim).congr' ?_
    filter_upwards [a,b,hm] with i ha hb h
    change _ = (A.scale i _).unit _ / (B.scale i _).unit _
    have inj : Set.InjOn (m i).token ((m i).slots : Set ℕ) :=
      fun _ _ _ _ he => congrArg Token.slot he
    rw [ha,hb,q.regulator_unit,q.regulator_unit,q.scale_unit,q.scale_unit,
      mul_div_mul_left _ _ (Scale.unit_pos _ _).ne', ← Finset.prod_div_distrib,
      Marker.word, Finset.prod_image inj, h.1.1]
    rfl

end Theme.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
