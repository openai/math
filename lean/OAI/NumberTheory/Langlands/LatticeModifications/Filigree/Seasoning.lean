module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
Standard seasoning for a chamber with a shared order. Rational-length hue, lift-indexed, in the short range, meeting the speed requirements of Consulate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

structure Seasoning (L : List S.Leg) where
  hue : Lift → S.clock.Color
  rat (u) : S.clock.RatLen (hue u)
  strict (u) : S.clock.Strict L (hue u)
  short (u j) : hue u j ∈ Set.Ioo 0 (1 / 2)
  bound (u i) : 1 ≤ slack u * S.clock.speed (hue u) i

lemma seasoning_exists {L : List S.Leg} (nd : L.Nodup) :
    Nonempty (Seasoning L) := by
  choose h r s sh using fun u => S.clock.exists_short_strict nd
    (lt_min (by norm_num : (0:ℝ) < 1/2) (Real.log_pos (one_lt_slack u)))
  refine ⟨⟨h,r,s,fun u j => ⟨(sh u j).1,(lt_min_iff.mp (sh u j).2).1⟩, ?_⟩⟩
  intro u i
  rw [ClockData.speed, ClockData.len, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
  refine (Real.exp_le_exp.mpr (lt_min_iff.mp (sh u _).2).2.le).trans ?_
  rw [Real.exp_log (one_pos.trans (one_lt_slack u))]

namespace Seasoning
variable {L : List S.Leg} (s : Seasoning L)

abbrev w (u i) := slack u * S.clock.speed (s.hue u) i

lemma small (u i) : s.w u i ≤ slack u :=
  mul_le_of_le_one_right (one_pos.trans (one_lt_slack u)).le <|
    inv_le_one_of_one_le₀ (Real.one_le_exp (s.short u _).1.le)

def thrum (g : Rise l Unit) (h : (g.y ()).order false = L) : Thrum g where
  w := s.w
  small := s.small
  stiff u := by
    refine ⟨?_, ?_, s.bound u⟩
    · rw [h]
      refine ⟨fun i => one_pos.trans_le (s.bound u i), ?_, ?_⟩
      · refine (s.strict u).pairwise.imp ?_
        intro i j e
        apply mul_lt_mul_of_pos_left _ (one_pos.trans (one_lt_slack u))
        simp only [ClockData.speed, ← one_div]
        apply one_div_lt_one_div_of_lt
        · exact Real.exp_pos _
        · apply Real.exp_lt_exp.mpr
          exact e _ _
      · intro i j
        apply ((s.small u _).trans_lt (slack_lt_two u)).trans_le
        have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
        exact hp.trans (le_mul_of_one_le_right (by positivity) (s.bound u _))
    · choose q eq using (s.rat u).speed
      refine ⟨fun i => u.1 * q i, funext fun i => ?_⟩
      unfold w slack
      rw [Rat.cast_mul,eq]

end Seasoning

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
