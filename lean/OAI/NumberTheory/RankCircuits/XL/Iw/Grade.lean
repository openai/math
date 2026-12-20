module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Depth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

/-- Commutation on graded. -/
def Grade (D : ι → End ℤ_[p] H) : Prop :=
  ∀ ⦃d x⦄, Cool D d x → ∀ i j, Cool D (d-3) (D i (D j x) - D j (D i x))

lemma Cool.trans {z : H} (hxy : Cool D d (x-y)) (hyz : Cool D d (y-z)) :
    Cool D d (x-z) := by
  simpa using hxy.add hyz

lemma Grade.swap (gr : Grade D) (hx : Cool D d x) (i j) :
    Cool D (d-3) (letter D i (letter D j x) - letter D j (letter D i x)) := by
  cases i with
  | none => simp [End.natCast_apply]
  | some i =>
    cases j with
    | none => simp [End.natCast_apply]
    | some j => exact gr hx i j

lemma Grade.perm (gr : Grade D) (hx : Cool D d x) (e : l.Perm l') :
    Cool D (d - (l.length+1)) (word D l x - word D l' x) := by
  induction e with
  | nil => rw [sub_self]; exact cool_zero _ _
  | cons i _ ih =>
    rw [List.length_cons, word_cons, word_cons, End.mul_apply, End.mul_apply, ← map_sub]
    exact (ih.hit i).mono (by omega)
  | swap i j l =>
    exact (gr.swap (hx.read l) j i).mono (by simp only [List.length_cons]; omega)
  | trans e1 _ ih₁ ih₂ =>
    refine ih₁.trans ?_
    rwa [e1.length_eq]

/-- Symbol operator (only canonical at leading degree). -/
def ink (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) : End ℤ_[p] H :=
  word D a.toList

@[simp] lemma ink_zero (D : ι → End ℤ_[p] H) : ink D 0 = 1 := by simp [ink]

@[simp] lemma ink_singleton (D : ι → End ℤ_[p] H) (i) : ink D {i} = letter D i := by
  simp [ink]

lemma ink_replicate (D : ι → End ℤ_[p] H) (n) (i) :
    ink D (Multiset.replicate n i) = letter D i ^ n := by
  rw [ink, ← word_replicate]
  congr 1
  apply List.perm_replicate.mp
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.coe_replicate]

lemma Cool.tint (hx : Cool D d x) (a) : Cool D (d - a.card) (ink D a x) := by
  simpa [ink] using hx.read a.toList

lemma Cool.blank (hx : Cool D d x) (a) (ha : d ≤ a.card) : ink D a x = 0 :=
  cool_zero_iff.mp ((hx.tint a).mono (by omega))

lemma Holds.tint (h : Holds D M) (hx : x ∈ M) (a) : ink D a x ∈ M := h.read _ hx

lemma commutes_ink (h : ∀ i, Commute f (D i)) (a) (x : H) :
    ink D a (f x) = f (ink D a x) := (commute_word_apply h _ x).symm

namespace Grade

variable (gr : Grade D)

include gr

lemma agree (hx : Cool D d x) (l : List (Option ι)) (a) (e : (l : Multiset (Option ι)) = a)
    (hd : d ≤ a.card + 1) : word D l x = ink D a x := by
  have h := gr.perm hx (l := l) (l' := a.toList)
    (by rw [← Multiset.coe_eq_coe, Multiset.coe_toList, e])
  rw [← Multiset.coe_card, e, Nat.sub_eq_zero_of_le hd, cool_zero_iff, sub_eq_zero] at h
  exact h

lemma dim (hx : Cool D (d+1) x)
    (h : ∀ a : Multiset (Option ι), a.card = d → ink D a x = 0) : Cool D d x := by
  intro l hl
  rw [gr.agree hx l l rfl (by simp [hl])]
  exact h _ hl

lemma match_ink (hx : Cool D (d+1) x) (hy : Cool D (d+1) y)
    (h : ∀ a : Multiset (Option ι), a.card = d → ink D a x = ink D a y) :
    Cool D d (x-y) :=
  gr.dim (hx.sub hy) fun a ha => by rw [map_sub, h a ha, sub_self]

lemma fuse (hx : Cool D d x) (a b : Multiset (Option ι)) (hd : d ≤ a.card + b.card + 1) :
    ink D a (ink D b x) = ink D (a+b) x := by
  have h := gr.agree hx (a.toList ++ b.toList) (a+b)
    (by rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]) (by simpa)
  rw [word_append] at h
  exact h

lemma erases (hx : Cool D d x) {a b : Multiset (Option ι)} (ha : ink D a x = 0) (hle : a ≤ b)
    (hd : d ≤ b.card + 1) : ink D b x = 0 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hle
  rw [Multiset.card_add] at hd
  rw [add_comm a c, ← gr.fuse hx c a (by omega), ha, map_zero]

lemma peel_p (hx : Cool D d x) (a : Multiset (Option ι)) (hd : d ≤ a.card + 2) :
    ink D (a + {none}) x = ink D a (p.val • x) := by
  rw [← gr.fuse hx a {none} (by simpa [← Nat.add_assoc] using hd),
    ink_singleton, letter_none, End.natCast_apply]

end Grade

lemma Grade.descend (gr : Grade D) (hx : ∃ d, Cool D d x)
    (kill : ∀ a : Multiset (Option ι), n ≤ a.card → Cool D (a.card+1) x → ink D a x = 0) :
    Cool D n x := by
  obtain ⟨d, hd⟩ := hx
  induction d with
  | zero => exact hd.mono (Nat.zero_le _)
  | succ d ih =>
    by_cases h : d+1 ≤ n
    · exact hd.mono h
    apply ih
    exact gr.dim hd fun a ha => kill a (by omega) (by rwa [ha])

end OAI.NumberTheory.RankCircuits.XL.Iw
