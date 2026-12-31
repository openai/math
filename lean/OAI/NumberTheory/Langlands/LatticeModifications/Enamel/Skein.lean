module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Stripe
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Capacity of rebatches

Display the usable batches in a kit as a growing number of
stripes (`row` of a token is its stripe). Despite exponential
subdivision of batches, each stripe has much more capacity per
width type than n².
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Filter

def bin (t : Token) : ℕ :=
  match t.kind with
  | .mark .. => 2 ^ t.addr.batch - 1
  | _ => t.idx % 2 ^ t.addr.batch

def row (t : Token) : ℕ :=
  stripe t.addr.batch (bin t)

/-- Capacity of a lane in each stripe, each role and each width
type. We can take n³ units for each type (nominal widths). -/
structure Ample (l : Lane) : Prop where
  steps : ∀ j < stripes l.n, ∀ r ≤ l.n, ∀ c ∈ l.shape,
    ∃ A ⊆ l.tokens, A.card = l.n ^ 3 * l.n.factorial ∧
      ∀ t ∈ A, row t = j ∧ t.addr.role = r ∧ t.slot = c.1 ∧
        t.kind = .step c.2
  dust : ∀ j < stripes l.n, ∀ r ≤ l.n, ∀ s ∈ l.shape.slots,
    ∃ A ⊆ l.tokens, A.card = l.n ^ 3 ∧
      ∀ t ∈ A, row t = j ∧ t.addr.role = r ∧ t.slot = s ∧
        t.kind = .dust (l.shape.onSlots {s})


lemma bin_lt (t : Token) : bin t < 2 ^ t.addr.batch := by
  have h := Nat.two_pow_pos t.addr.batch
  unfold bin
  split
  · omega
  · exact Nat.mod_lt _ h

/-- In particular a mark in the last kit batch is in the rear,
even later than the ordinary allotment of stripes. -/
lemma rear {t : Token} {n : ℕ} (h : t.addr.batch = n) : stripes n ≤ row t := by
  subst n
  unfold row stripe stripes
  omega

lemma sparse {I : Type} {U : UFrame I} {A : I → Tokens} {n : I → ℕ}
    (h : Tendsto n U.f atTop)
    (e : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr.n = n i)
    (s : BatchSpare U A) (k : ℕ) :
    ∀ᶠ i in U.f, ∀ t ∈ A i, k * (row t + 1) ≤ stripes (n i) := by
  obtain ⟨f, h₁, h₂⟩ := s
  have hf : ∀ᶠ i in U.f, k + 2 ≤ f (n i) :=
    (h₁.comp h).eventually (eventually_ge_atTop _)
  filter_upwards [hf, h₂, e] with i hk h₂ e t ht
  have hi := h₂ t ht
  rw [e t ht] at hi
  exact stripe_bill (bin_lt t) (by omega)

open Finset


private lemma fat {n b : ℕ} (hb : 0 < b) :
    n * n.factorial ≤ (Lane.history b n).card := by
  -- The history includes all step tokens in batch zero
  -- in a dummy lane.
  let c : Col := (0, 0)
  let l : Lane := ⟨n, 0, {c}⟩
  have hp : l ∈ Lane.pool n := by
    refine mem_biUnion.mpr ⟨n, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), mem_image.mpr ⟨{c}, ?_, rfl⟩⟩⟩
    simp [c]
  let f := l.step 0 0 c
  have hf : Function.Injective f := fun _ _ e => congrArg Token.idx e
  have inc : (range (n * n.factorial)).image f ⊆ Lane.history b n := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    have h : n ≤ l.capacity 0 := by
      change l.n ≤ _
      unfold Lane.capacity
      omega
    have h' := (mem_range.mp hi).trans_le (Nat.mul_le_mul_right _ h)
    exact Lane.history_of_lt hp (Lane.listed_step (Nat.zero_le _) (Nat.zero_le _)
      (mem_singleton_self c) h') hb
  simpa only [card_image_of_injective _ hf, card_range] using card_le_card inc

private lemma spare_capacity (l : Lane) {b : ℕ}
    (hn : 8 ≤ l.n) (hb : 0 < b) (hb' : b ≤ l.n) :
    l.n ^ 3 * 2 ^ b ≤ l.capacity b := calc
  _ ≤ l.n ^ 3 * 2 ^ l.n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb')
  _ = l.n * (l.n ^ 2 * 2 ^ l.n) := by rw [← mul_assoc, ← pow_succ']

  _ ≤ l.n * l.n.factorial := Nat.mul_le_mul_left _ (storyboard_scale hn)
  _ ≤ (Lane.history b l.n).card := fat hb
  _ ≤ l.capacity b := by unfold Lane.capacity; omega

/-- Sample tokens at a fixed residue modulo `p`. -/
private lemma sample (l : Lane) (q budget : ℕ) {i p : ℕ}
    (hi : i < p) (hq : q * p ≤ budget)
    (P : Token → Prop) (f : ℕ → Token)
    (inj : ∀ k, (f k).idx = k)
    (g : ∀ k < budget, k % p = i → l.Listed (f k) ∧ P (f k)) :
    ∃ A ⊆ l.tokens, A.card = q ∧ ∀ t ∈ A, P t := by
  let a (r : ℕ) := i + r * p
  have pos : 0 < p := by omega
  have hu : Function.Injective (f ∘ a) := by
    intro r s e
    have e' : f (a r) = f (a s) := e
    have d := congrArg Token.idx e'
    rw [inj, inj] at d
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel d)
  let A := (range q).image (f ∘ a)
  have ok : ∀ t ∈ A, l.Listed t ∧ P t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    apply g (a r)
    · have r' := Nat.mul_le_mul_right p (mem_range.mp hr)
      rw [Nat.succ_mul] at r'
      unfold a
      omega
    · simp [a, Nat.mod_eq_of_lt hi]
  exact ⟨A, fun _ k => (ok _ k).1.mem, (card_image_of_injective _ hu).trans (card_range _),
    fun _ k => (ok _ k).2⟩

theorem ample_dust {l : Lane} (h : 8 ≤ l.n) :
    ∀ j < stripes l.n, ∀ r ≤ l.n, ∀ s ∈ l.shape.slots,
    ∃ A ⊆ l.tokens, A.card = l.n ^ 3 ∧
      ∀ t ∈ A, row t = j ∧ t.addr.role = r ∧ t.slot = s ∧
        t.kind = .dust (l.shape.onSlots {s}) ∧ t.idx < l.n ^ 3 * 2 ^ l.n := by
  intro j hj r hr s hs
  obtain ⟨b, hb, bn, i, hi, e⟩ := stripe_filled hj
  refine sample l _ _ hi (le_refl _)
    _ (l.dust b r s) (fun _ => rfl) ?_
  intro k hk h'
  exact ⟨Lane.listed_dust bn.le hr hs (hk.trans_le (spare_capacity l h hb bn.le)),
    (congrArg (stripe b) h').trans e, rfl, rfl, rfl,
    hk.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bn.le))⟩

theorem ample {l : Lane} (h : 8 ≤ l.n) : Ample l where
  steps j hj r hr c hc := by
    obtain ⟨b, hb, bn, i, hi, e⟩ := stripe_filled hj
    have hq : l.n ^ 3 * l.n.factorial * 2 ^ b ≤ l.capacity b * l.n.factorial := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (spare_capacity l h hb bn.le)
    refine sample l _ _ hi hq _ (l.step b r c) (fun _ => rfl) ?_
    intro k hk h'
    exact ⟨Lane.listed_step bn.le hr hc hk,
      (congrArg (stripe b) h').trans e, rfl, rfl, rfl⟩
  dust j hj r hr s hs := by
    obtain ⟨A, sub, card, hall⟩ := ample_dust h j hj r hr s hs
    refine ⟨A, sub, card, fun t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hall t ht
    exact ⟨h₁, h₂, h₃, h₄⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
