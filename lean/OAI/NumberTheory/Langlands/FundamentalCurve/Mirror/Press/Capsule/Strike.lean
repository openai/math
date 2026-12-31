module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Slot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.BurstTensor

/-!
# Strike one position in the repeated capsule

The left/right seed templates are idle off the charged axis, so
whatever matching is used they select a single active pair. `Prepared`
says the seed exploits an offer there. It yields, via `receives`,
the local returns at the width determined by that pair's bit; all
returns together at a pulse index are Lease-emitted at the pot,
at degree d by summing d and zeros.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open scoped Ac
open Filter

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]

structure Strike (u : Capsule τ N) (J : Type) (d : ℕ) where
  l : J → Burst τ u.left d
  r : J → Burst τ u.right d

namespace Strike

variable {u : Capsule τ N} {d : ℕ} (s : Strike u J d)

def atPair (π : Equiv.Perm J) (i : J) : Burst τ (u.left ⊗ₒ u.right) d :=
  (s.l i).tensor (s.r (π i))

variable [Abel N] [DecidableEq J]

structure Prepared (j : J ⊕ J) : Prop where
  offers (π : Equiv.Perm J) :
    let k := pair π j
    u.Offers (port π k (Pi.single j 1)) (s.atPair π k)
  idle (π : Equiv.Perm J) (i : J) : i ≠ pair π j → s.l i = .idle ∧ s.r (π i) = .idle

/-- Return pulses locally. -/
structure Receives (j : J ⊕ J) (π : Equiv.Perm J) (b : J → Bool)
    {n : ℕ} (post : ∀ i, Burst τ (u.layers.obj (b i)) n) : Prop where
  active : (post (pair π j)).Reliable
  lift :
    let k := pair π j
    (s.atPair π k).Lifts (post k) (u.layers.inc (b k)) (u.layers.read (b k))
  idle (i) : i ≠ pair π j → post i = .idle
  emits (l) :
    (u.rate π b).emits (Pi.single j 1) d ((Burst.all post).pulse l)

end Strike

variable {u : Capsule τ N} [Abel N] [Measured N] [DecidableEq J] {sg : Signs τ N}

omit [Fintype J] in
lemma Good.strike (hu : u.Good sg) (j : J ⊕ J) :
    ∀ᶠ d in atTop, ∃ s : Strike u J d, s.Prepared j := by
  cases j with
  | inl k =>
    filter_upwards [hu.left] with d ⟨pre, hp⟩
    let s : Strike u J d := ⟨fun i => if i = k then pre else .idle, fun _ => .idle⟩
    refine ⟨s, ?_, ?_⟩
    · intro π
      simp only [pair, Sum.elim_inl, id, Strike.atPair, s, ↓reduceIte]
      rw [show port π k (Pi.single (.inl k) 1) = (1, 0) by simp [port]]
      exact hp
    · intro π i hi
      change i ≠ k at hi
      exact ⟨ite_eq_right hi, rfl⟩
  | inr k =>
    filter_upwards [hu.right] with d ⟨pre, hp⟩
    let s : Strike u J d := ⟨fun _ => .idle, fun i => if i = k then pre else .idle⟩
    refine ⟨s, ?_, ?_⟩
    · intro π
      simp only [pair, Sum.elim_inr, Strike.atPair, s, Equiv.apply_symm_apply, ↓reduceIte]
      rw [show port π (π.symm k) (Pi.single (.inr k) 1) = (0, 1) by simp [port]]
      exact hp
    · intro π i hi
      have : π i ≠ k := fun he => hi (π.eq_symm_apply.mpr he)
      exact ⟨rfl, ite_eq_right this⟩

lemma Strike.Prepared.receives {d : ℕ} {j : J ⊕ J} {s : Strike u J d}
    (hs : s.Prepared j) (hu : u.Good sg) (hsg : Signs.Closed sg)
    (π : Equiv.Perm J) (b : J → Bool) {n : ℕ}
    (hn : n = width d (b (pair π j))) :
    ∃ post : ∀ i, Burst τ (u.layers.obj (b i)) n, s.Receives j π b post := by
  let k := pair π j
  have := hs.offers π (b k)
  rw [← hn] at this
  obtain ⟨w, hr, he, hl⟩ := this
  let post := Function.update (β := fun i => Burst τ (u.layers.obj (b i)) n)
    (fun _ => .idle) k w
  have eq : post (pair π j) = w := Function.update_self ..
  have hid (i) (hi : i ≠ k) : post i = .idle := Function.update_of_ne hi ..
  refine ⟨post, eq ▸ hr, ?_, hid, ?_⟩
  · dsimp only; rw [eq]; exact hl
  · intro l
    rw [show (d : ℤ) = ∑ i, if i = k then (d : ℤ) else 0 by simp]
    refine Lease.all_emits _ _ _ (fun i => (post i).pulse l) fun i => ?_
    change (u.lease (b i)).emits (port π i _) _ _
    split_ifs with hi
    · subst i; rw [eq]; exact he l
    · rw [port_eq_zero _ _ _ hi, hid _ hi]
      exact hsg.zero (hu.signs (b i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
