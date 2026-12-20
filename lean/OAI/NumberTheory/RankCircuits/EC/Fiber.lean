module
public import OAI.NumberTheory.RankCircuits.EC.Reduction

/-!
# Frobenius on the residue curve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

def RF.modMap (p : Nat.Primes) : ZMod p.val →+* RF p :=
  ZMod.castHom dvd_rfl _

variable {p : Nat.Primes}

lemma RF.pow_fixed {x : RF p} :
    x ^ p.val = x ↔ ∃ c, modMap p c = x := by
  constructor
  · exact fun h ↦ (bot_le : ⊥ ≤ (modMap p).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr h)
  · rintro ⟨c,rfl⟩
    rw [←map_pow,ZMod.pow_card]

lemma Curve.card_bound {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G]
    (C : Curve a b F G) [Finite F] :
    Nat.card G ≤ 2 * (Nat.card F)^2 := by
  classical
  have h := Nat.card_le_card_of_injective
    (fun p ↦ (decide (p = 0), C.x p, C.y p)) (by
      intro p q e
      simp only [Prod.mk.injEq,decide_eq_decide] at e
      exact C.ext e.1 e.2.1 e.2.2)
  simpa [Nat.card_prod,sq] using h

namespace Model

abbrev Small (E : Model) (p : Nat.Primes) :=
  Points E.a E.b (ZMod p.val)

def count (E : Model) (p : Nat.Primes) := Nat.card (E.Small p)

lemma tr_count (E : Model) (p) : E.tr p = p.val + 1 - E.count p := rfl

namespace Good

variable {E : Model} (h : E.Good p)

def frob : E.Fiber p →+ E.Fiber p :=
  h.fiber.map h.fiber (frobenius _ p.val)

lemma frob_x (P) : h.fiber.x (h.frob P) = h.fiber.x P ^ p.val :=
  h.fiber.x_map ..

lemma frob_y (P) : h.fiber.y (h.frob P) = h.fiber.y P ^ p.val :=
  h.fiber.y_map ..

lemma frob_zero (P) : h.frob P = 0 ↔ P = 0 := h.fiber.map_zero_iff ..

lemma frob_fixed (P) : h.frob P = P ↔
    h.fiber.x P ^ p.val = h.fiber.x P ∧ h.fiber.y P ^ p.val = h.fiber.y P := by
  rw [←frob_x, ←frob_y]
  exact ⟨fun e ↦ by simp [e], fun ⟨x,y⟩ ↦ h.fiber.ext (h.frob_zero P) x y⟩

def small : Curve E.a E.b (ZMod p.val) (E.Small p) :=
  standard.curve (h.smooth _)

def smallMap : E.Small p →+ E.Fiber p :=
  h.small.map h.fiber (RF.modMap p)

lemma smallMap_injective : Function.Injective h.smallMap :=
  h.small.map_injective ..

lemma smallMap_range (P) : (∃ Q, h.smallMap Q = P) ↔ h.frob P = P := by
  rw [frob_fixed, RF.pow_fixed, RF.pow_fixed]
  exact h.small.mem_range ..

include h in
lemma count_pos : 0 < E.count p := @Nat.card_pos _ _ h.small.finite

include h in
lemma count_bound : E.count p ≤ 2 * p.val ^ 2 := by
  simpa [count,Nat.card_eq_fintype_card] using h.small.card_bound

lemma count_fixed {P} (e : h.frob P = P) : E.count p • P = 0 := by
  obtain ⟨Q,rfl⟩ := (h.smallMap_range P).mpr e
  have := h.small.finite
  let := Fintype.ofFinite (E.Small p)
  rw [count, Nat.card_eq_fintype_card, ←map_nsmul, card_nsmul_eq_zero, map_zero]

end Good
end Model
end OAI.NumberTheory.RankCircuits.EC
