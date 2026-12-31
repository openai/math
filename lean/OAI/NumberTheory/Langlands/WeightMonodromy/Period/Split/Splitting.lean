module

public import OAI.SetTheory.Langlands.Few
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Splitting injections with small additive errors

Finite variant, restricted to the input needed in the proof of the powers
bound. Compare P7 period-flags lem:splitletters. We need split injections into
coefficient words with small additive errors; in the application the hypothesis
of genuine injectivity is available by the choice of counterexample.

Idea:
* If the target is finite and the image is dense, cover by translates of the
  image difference set (Ruzsa). Then extend an actual inverse to a map
  splitting in both directions up to small errors; it must then be
  approximately additive.
* For a target cyclic of prime order and arbitrary density, enlarge the
  input by a cyclic factor of size similar to the reciprocal density, and
  the output by a progression of that size, preserving injectivity.
* The number-field representatives in our application let us encode our
  target into such a prime cyclic group.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Split

open SetTheory.Langlands

open Function

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable {c : ℕ}

private def invBound (c r : ℕ) : ℕ := r * (r * r) * c * c

private theorem inv_add {r : ℕ} {f : A → B} {g : B → A}
    (hf : FewAdd c f) (hi : Injective f)
    (h : Few r fun b => b - f (g b)) :
    FewAdd (invBound c r) g := by
  -- By injectivity reduce to few values of f(err g).
  let x : B × B → B := Prod.fst
  let y : B × B → B := Prod.snd
  have h₁ := (h.comp (fun p => x p + y p)).neg.add ((h.comp x).add (h.comp y))
  have h₂ := hf.sub_errors (fun p => g (x p + y p)) (fun p => g (x p))
  have h₃ := hf.sub_errors (fun p => g (x p + y p) - g (x p)) (fun p => g (y p))
  have h₄ : Few (invBound c r) (fun p => f (g (x p + y p) - g (x p) - g (y p))) :=
    ((h₁.add h₂).add h₃).congr fun _ => by abel
  exact h₄.of_ker fun _ _ h' => hi h'

open scoped Pointwise in
private theorem dense_inv [Finite A] [Finite B] {f : A → B} {d : ℕ}
    (hf : FewAdd c f) (hi : Injective f)
    (hd : Nat.card B ≤ d * Nat.card A) :
    ∃ g, LeftInverse g f ∧ FewAdd (invBound c (d * c + 1)) g := by
  let S := Set.range f
  have hk : (Nat.card ((Set.univ : Set B) + S) : ℝ) ≤ d * (Nat.card S : ℝ) := by
    have := Nat.card_le_card_of_injective
      (Subtype.val : (Set.univ : Set B) + S → B) Subtype.val_injective
    rw [show Nat.card S = Nat.card A from (Nat.card_congr (Equiv.ofInjective f hi)).symm]
    exact_mod_cast this.trans hd
  obtain ⟨T, _, hT, hcover, _⟩ :=
    Set.ruzsa_covering_add Set.finite_univ (Set.toFinite S) (Set.range_nonempty f) hk
  let e : T × (A × A) → B := fun p =>
    (p.1 : B) - (f (p.2.1 - p.2.2) - f p.2.1 + f p.2.2)
  have ht : Few d (fun p : T × (A × A) => (p.1 : B)) := by
    apply Few.of_subset (fun p => p.1.property)
    rw [Set.encard_le_coe_iff_finite_ncard_le]
    rw [Nat.card_coe_set_eq] at hT
    exact ⟨Set.toFinite _, by exact_mod_cast hT⟩
  have he : Few (d * c) e :=
    ht.sub (hf.sub_errors (fun p : T × (A × A) => p.2.1) (fun p => p.2.2))
  have h : ∀ b : B, ∃ a : A, (b ∈ S → f a = b) ∧ b - f a ∈ insert 0 (Set.range e) := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨a, fun _ => rfl, by simp⟩
    · obtain ⟨t, ht, _, ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, rfl⟩ := hcover (Set.mem_univ b)
      refine ⟨x - y, fun hb' => False.elim (hb hb'), Or.inr ⟨(⟨t, ht⟩, x, y), ?_⟩⟩
      dsimp only [e]; abel
  choose g h₁ h₂ using h
  refine ⟨g, fun a => hi (h₁ _ ⟨a, rfl⟩), inv_add hf hi (Few.of_subset h₂ ?_)⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact (Set.encard_insert_le _ _).trans (add_le_add he le_rfl)

private theorem few_card {X Y : Type} [Finite Y] (f : X → Y) : Few (Nat.card Y) f := by
  refine Few.of_subset (S := Set.univ) (fun _ => trivial) ?_
  rw [Set.encard_le_coe_iff_finite_ncard_le, Set.ncard_univ]
  exact ⟨Set.toFinite _, le_rfl⟩

variable [Finite A] {q : ℕ} [Fact q.Prime]

/-- Choose stride avoiding differences for the first `l` multiples.
Bad strides number at most #(differences) * l. -/
private theorem stride {f : A → ZMod q} (hf : FewAdd c f)
    {l : ℕ} (hl : l < q) (h : Nat.card A * c * l < q) :
    ∃ t : ZMod q, ∀ a b i, 0 < i → i ≤ l → f a - f b ≠ (i : ℕ) * t := by
  let ix : (A × A) × Fin l → Fin l := Prod.snd
  let bad (p : (A × A) × Fin l) :=
    (f p.1.1 - f p.1.2) / ((p.2.val + 1 : ℕ) : ZMod q)
  have hdiff := hf.differences (few_card (fun p : (A × A) × Fin l => p.1.1 - p.1.2))
  have hix := (few_card ix)
  rw [Nat.card_fin] at hix
  have hb : Few (Nat.card A * c * l) bad :=
    hdiff.map₂ hix (fun x j => x / ((j.val + 1 : ℕ) : ZMod q))
  have : ¬ Surjective bad := by
    intro hs
    have := hb.ncard_le
    rw [Set.range_eq_univ.mpr hs, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at this
    exact h.not_ge this
  obtain ⟨t, ht⟩ := not_forall.mp this
  refine ⟨t, fun a b i h0 hi he => ht ⟨((a,b), ⟨i - 1, by omega⟩), ?_⟩⟩
  have hn : (i : ZMod q) ≠ 0 := by
    intro hz
    have : i = 0 := by
      rw [← ZMod.val_natCast_of_lt (hi.trans_lt hl), hz, ZMod.val_zero]
    exact h0.ne' this
  dsimp only [bad]
  rw [Nat.sub_add_cancel h0, div_eq_iff hn, he, mul_comm]

private theorem few_val_mul {n : ℕ} [NeZero n] (t : ZMod q) :
    FewAdd 2 (fun i : ZMod n => (i.val : ZMod q) * t) := by
  apply Few.of_subset (S := {0, -((n : ZMod q) * t)})
  · rintro ⟨i,j⟩
    dsimp only
    rw [ZMod.val_add]
    by_cases h : i.val + j.val < n
    · left
      rw [Nat.mod_eq_of_lt h, Nat.cast_add, add_mul]
      abel
    · have h' : i.val + j.val - n < n := by
        have := i.val_lt; have := j.val_lt; omega
      right
      apply Set.mem_singleton_iff.mpr
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt h',
        Nat.cast_sub (le_of_not_gt h), Nat.cast_add, sub_mul, add_mul]
      abel
  · exact (Set.encard_insert_le _ _).trans (by simp [one_add_one_eq_two])

private def cycBound (c : ℕ) : ℕ :=
  invBound (c * 2) ((c + 1) * (c * 2) + 1)

/-- Embed the map in a bigger one which reduces to `dense_inv`. -/
private theorem cyc_inv {f : A → ZMod q} (hf : FewAdd c f) (hi : Injective f) :
    ∃ g, LeftInverse g f ∧ FewAdd (cycBound c) g := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  let d := Nat.card A * (c + 1)
  have hd : 0 < d := mul_pos Nat.card_pos (Nat.succ_pos _)
  let l := (q - 1) / d
  have hlo : l < q := (Nat.div_le_self ..).trans_lt (by omega)
  have hnum : Nat.card A * c * l < q := by
    have h : Nat.card A * c ≤ d := Nat.mul_le_mul_left _ c.le_succ
    rw [mul_comm]
    exact ((Nat.mul_le_mul_left l h).trans (Nat.div_mul_le_self ..)).trans_lt (by omega)
  obtain ⟨t, ht⟩ := stride hf hlo hnum
  let F (x : A × ZMod (l + 1)) := f x.1 + (x.2.val : ZMod q) * t
  have hF : FewAdd (c * 2) F :=
    (hf.precomp (AddMonoidHom.fst A (ZMod (l+1)))).add
      ((few_val_mul t).precomp (AddMonoidHom.snd A (ZMod (l+1))))
  have neq {a b : A} {j k : ZMod (l + 1)} (h : j.val < k.val) : F (a,j) ≠ F (b,k) := by
    intro he
    dsimp only [F] at he
    apply ht a b (k.val - j.val) (by omega) (by have := k.val_lt; omega)
    rw [Nat.cast_sub h.le, sub_mul, sub_eq_sub_iff_add_eq_add]
    rw [he, add_comm]
  have hiF : Injective F := by
    rintro ⟨a,j⟩ ⟨b,k⟩ he
    have hj : j = k := by
      apply ZMod.val_injective
      exact le_antisymm (le_of_not_gt fun h => neq h he.symm) (le_of_not_gt fun h => neq h he)
    cases hj
    exact Prod.ext (hi (add_right_cancel he)) rfl
  have hdF : Nat.card (ZMod q) ≤ (c + 1) * Nat.card (A × ZMod (l + 1)) := by
    have key : q ≤ d * (l + 1) := by
      have : q - 1 < d * (l + 1) := Nat.lt_mul_div_succ _ hd
      omega
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
      Nat.card_eq_fintype_card (α := ZMod (l + 1)), ZMod.card,
      ← mul_assoc, mul_comm (c + 1)]
    exact key
  obtain ⟨g, hg, hg'⟩ := dense_inv hF hiF hdF
  refine ⟨_, ?_, hg'.postcomp (AddMonoidHom.fst _ _)⟩
  intro a
  change (g (f a)).1 = a
  rw [show f a = F (a,0) by simp [F], hg]

variable {M : Type} [AddCommGroup M]

private theorem separate (sep : ∀ x : M, x ≠ 0 → ∃ g : M →+ ℤ, g x ≠ 0)
    {S : Set M} (hS : S.Finite) :
    ∃ f : M →+ ℤ, ∀ y ∈ S, f y = 0 → y = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S _ hS ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases h : f x = 0 → x = 0
    · exact ⟨f, by simpa using And.intro h hf⟩
    obtain ⟨hx, hx0⟩ := Classical.not_imp.mp h
    obtain ⟨g, hg⟩ := sep x hx0
    obtain ⟨n, hn⟩ := (hS.image (fun y => (f y).natAbs)).bddAbove
    let k := n + 1
    refine ⟨f + k • g, fun y hy he => ?_⟩
    have e : f y + k * g y = 0 := by simpa [nsmul_eq_mul] using he
    rcases hy with rfl | hy
    · simp [hx, hg, k] at e
      omega
    refine hf y hy (by_contra fun hne => ?_)
    have hd : (k : ℤ) ∣ f y := ⟨-(g y), by rwa [mul_neg, eq_neg_iff_add_eq_zero]⟩
    have hlt := Int.natAbs_le_of_dvd_ne_zero hd hne
    rw [Int.natAbs_natCast] at hlt
    exact (Nat.not_succ_le_self n) (hlt.trans (hn ⟨y, hy, rfl⟩))

private theorem separated_inv (sep : ∀ x : M, x ≠ 0 → ∃ g : M →+ ℤ, g x ≠ 0)
    {f : A → M} (hf : FewAdd c f) (hi : Injective f) :
    ∃ g, LeftInverse g f ∧ FewAdd (cycBound c) g := by
  let d (p : A × A) := f p.1 - f p.2
  obtain ⟨m, hm⟩ := separate sep (Set.finite_range d)
  obtain ⟨n, hn⟩ := (Set.finite_range (fun p => (m (d p)).natAbs)).bddAbove
  obtain ⟨p, hp, hprim⟩ := Nat.exists_infinite_primes (n+1)
  have : Fact p.Prime := ⟨hprim⟩
  let k := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp m
  have hin : Injective (fun x => k (f x)) := by
    intro x y he
    refine hi (sub_eq_zero.mp (hm _ ⟨(x,y),rfl⟩ ?_))
    have hd : k (f x - f y) = 0 := by rwa [map_sub, sub_eq_zero]
    have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd (m (f x - f y)) p).mp hd
    by_contra h
    have hp' := Int.natAbs_le_of_dvd_ne_zero hd' h
    rw [Int.natAbs_natCast] at hp'
    exact (Nat.not_succ_le_self n) (hp.trans (hp'.trans (hn ⟨(x,y), rfl⟩)))
  obtain ⟨g, hg, hg'⟩ := cyc_inv (hf.postcomp k) hin
  exact ⟨_, hg, hg'.precomp k⟩

/-- A bound independent of group sizes. -/
public def bound (c d : ℕ) : ℕ :=
  let n := cycBound (c * d * d)
  d * n * n

/-- If a finite input injects into the target and the target has an injective
encoding into a free abelian group, both with few additive errors,
then the injection has a left inverse with few additive errors too. -/
public theorem inverse {d : ℕ} {f : A → B} {e : B → M}
    (hf : FewAdd c f) (hi : Injective f) (he : FewAdd d e) (hei : Injective e)
    (sep : ∀ x : M, x ≠ 0 → ∃ g : M →+ ℤ, g x ≠ 0) :
    ∃ g, LeftInverse g f ∧ FewAdd (bound c d) g := by
  obtain ⟨g, hg, hg'⟩ := separated_inv sep (he.comp hf) (hei.comp hi)
  exact ⟨_, hg, hg'.comp he⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Split
