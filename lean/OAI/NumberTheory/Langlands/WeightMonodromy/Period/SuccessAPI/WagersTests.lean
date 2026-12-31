module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Wagers
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockBounds
import OAI.ArithmeticGeometry.Langlands.Codec.Carries

/-!
# Outer quantifier step from Success to ranks and powers outcomes
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Filter

namespace SuccessAPI

variable {ready : Spread → Prop} (api : SuccessAPI ready) {P : Spread} (h : ready P)

include api h

theorem rank (T : RankTest P) : T.Outcome := by
  let c : Challenge := ⟨P, true, T.m, 0, 0, 0, 1, T.le_m, by simp,
    fun b => ⟨_, (P.sheet b).codec.fewAdd_τ⟩⟩
  obtain ⟨n, hn⟩ := c.exists_loud
  obtain ⟨t₀, good⟩ := api _ h hn
  obtain ⟨s, hs⟩ := Clock.exists_of_frequently (eventually_ge_atTop t₀).frequently
  let I (b : Bool) := cond b T.I₂ T.I₁
  have bound (b : Bool) :
      (I b).card + ((P.sheet (!b)).co \ I (!b)).card ≤ P.first.co.card := by
    by_contra! bad
    apply (good s hs).rank
    exact {
      rank := rfl
      c := T.c
      I := I
      sub := by rintro (_|_); exact T.sub₁; exact T.sub₂
      fills := by rintro (_|_); exact T.fills₁; exact T.fills₂
      b := b
      gap := bad
    }
  have hc : P.first.co.card = T.I₁.card + (P.first.co \ T.I₁).card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card T.sub₁]
  exact ⟨Nat.le_of_add_le_add_right ((bound true).trans hc.le),
    Nat.le_of_add_le_add_left ((bound false).trans hc.le)⟩

theorem power (T : PowerTest P) : T.Outcome := by
  intro M j₀
  refine (eventually_ge_atTop (1 + P.δ * (P.f * P.α) * M)).mono fun N hN => ?_
  let c : Challenge := ⟨P, false, T.m, 0, M, j₀, N, T.le_m, hN,
    fun b => ⟨_, (P.sheet b).codec.fewAdd_τ⟩⟩
  obtain ⟨n, hn⟩ := c.exists_loud
  obtain ⟨t₀, good⟩ := api _ h hn
  change ∀ᶠ t in atTop, CodecTest.Collision P.first.codec (c.b t) (c.B t) (c.n t)
    (T.c (c.late t) T.a)
  by_contra bad
  obtain ⟨s, hs⟩ := Clock.exists_of_frequently
    ((not_eventually.mp bad).and_eventually (eventually_ge_atTop t₀))
  refine (good s (fun i => (hs i).2)).power ?_
  refine {
    rank := rfl
    c := fun i => T.c (c.late (s.t i))
    relation := fun _ => T.relation _
    a := T.a
    row := T.r
    dual_a := T.dual_a
    dual := fun k h => (T.dual k h).imp_right fun H _ => H _
    inject := ?_
  }
  intro i
  exact of_not_not fun h => (hs i).1 (fun _ => h)

end SuccessAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
