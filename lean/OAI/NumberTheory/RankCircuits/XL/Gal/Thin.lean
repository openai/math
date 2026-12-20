module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes}

/-- At most p^n elements. -/
def Thin (p : Nat.Primes) (n : ℕ) (X : Type) : Prop := Finite X ∧ Nat.card X ≤ (p : ℕ)^n

namespace Thin

variable {X Y : Type} {m n : ℕ}

lemma inj (h : Thin p n Y) (f : X → Y) (hf : Function.Injective f) : Thin p n X :=
  have := h.1
  ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective _ hf).trans h.2⟩

lemma cancel [Nonempty Y] (h : Thin p n (X × Y)) (hy : (p : ℕ)^m ≤ Nat.card Y)
    {r : ℕ} (hn : n ≤ r + m) : Thin p r X := by
  have := h.1
  refine ⟨Finite.of_injective (fun x => (x, (Classical.ofNonempty : Y)))
    (fun _ _ e => congrArg Prod.fst e), ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos p.2.pos m)
  rw [← pow_add]
  exact (Nat.mul_le_mul_left _ hy).trans ((Nat.card_prod X Y).ge.trans
    (h.2.trans (Nat.pow_le_pow_right p.2.pos hn)))

lemma card_p : Nat.card (ZMod p) = (p : ℕ) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma card_module (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V = (p : ℕ)^Module.finrank (ZMod p) V :=
  (Module.natCard_eq_pow_finrank (K := ZMod p)).trans (by rw [card_p])

/-- At most n linear forms suffice, if the full family separates. -/
lemma detect {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (h : Thin p n V) {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin n → J, ∀ v, (∀ j, f (g j) v = 0) → v = 0 := by
  induction n generalizing V with
  | zero =>
    have := h.1
    cases nonempty_fintype V
    have hc := h.2
    rw [Nat.card_eq_fintype_card, pow_zero, Fintype.card_le_one_iff] at hc
    exact ⟨Fin.elim0, fun v _ => hc v 0⟩
  | succ n ih =>
    by_cases e : ∀ v i, f i v = 0
    · exact ⟨Classical.ofNonempty, fun v _ => sep v (e v)⟩
    push Not at e
    obtain ⟨v, i, hi⟩ := e
    have hd : Thin p (n+1) ((f i).ker × ZMod p) := by
      refine h.inj (fun t => t.1.val + t.2 • v) ?_
      rintro ⟨x,a⟩ ⟨y,b⟩ (e : x.val + a • v = y.val + b • v)
      have e' := congrArg (f i) e
      rw [map_add, map_add, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
        map_smul, map_smul, zero_add, zero_add] at e'
      obtain rfl : a = b := mul_right_cancel₀ hi e'
      exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
    have hk : Thin p n (f i).ker :=
      hd.cancel (m := 1) (by rw [pow_one, card_p]) le_rfl
    obtain ⟨g,hg⟩ := ih hk (fun j => (f j).comp (f i).ker.subtype)
      (fun x hx => Subtype.ext (sep _ hx))
    refine ⟨Fin.cons i g, fun x hx => ?_⟩
    exact congrArg Subtype.val (hg ⟨x, hx 0⟩ (fun j => hx j.succ))

lemma coordinates {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {J : Type} [Nonempty J] (f : J → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ g : Fin (Module.finrank (ZMod p) V) → J,
      Function.Bijective fun v j => f (g j) v := by
  obtain ⟨g,hg⟩ := detect ⟨inferInstance,(card_module p V).le⟩ f sep
  cases nonempty_fintype V
  refine ⟨g, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply hg
    intro j
    rw [map_sub, sub_eq_zero]
    exact congrFun h j
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_module p V,
      Nat.card_fun, Nat.card_fin, card_p]

end Thin

end OAI.NumberTheory.RankCircuits.XL.Gal
