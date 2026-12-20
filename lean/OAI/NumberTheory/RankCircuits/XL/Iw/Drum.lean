module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Strings
public import OAI.NumberTheory.RankCircuits.XL.Iw.Roller

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

/-- Cyclic cubic. -/
def drum {R V : Type} [AddCommMonoid R] [AddCommGroup V] (F : R → V) (a b c : R) : V :=
  F (a+a+a) + F (b+b+b) + F (c+c+c) -
  (F (a+a+b) + F (b+b+c) + F (c+c+a)) + F (a+b+c)

lemma drum_cycle {R V : Type} [AddCommMonoid R] [AddCommGroup V] (F : R → V) (a b c : R) :
    drum F a b c = drum F b c a := by
  rw [drum, drum, show a+b+c=b+c+a by ac_rfl]; abel

lemma drum_fourth {R V : Type} [AddCommMonoid R] [AddCommGroup V]
    (F : R → V) (a b c : R)
    (h₁ : F (a+a+b + a) = F (a+b+b + a))
    (h₂ : F (a+a+b + b) = F (a+b+b + b))
    (h₃ : F (a+a+c + c) = F (a+c+c + c))
    (h₄ : F (a+a+b + c) = F (a+b+b + c)) :
    drum (fun u => F (u+a)) a b c = F (a+a+a+a) := by
  rw [drum, h₁,
    show a+b+b+a = a+a+b+b by ac_rfl, h₂,
    show c+c+a+a = a+a+c+c by ac_rfl, h₃,
    show a+b+c+a = a+a+b+c by ac_rfl, h₄]
  rw [show b+b+b+a = a+b+b+b by ac_rfl,
    show c+c+c+a = a+c+c+c by ac_rfl,
    show b+b+c+a = a+b+b+c by ac_rfl]
  abel

lemma Rolls.of_word (D : ι → End ℤ_[p] H) (hl : 0 < l.length) (hn : none ∉ l) :
    Rolls D (word D l) := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    cases i with
    | none => simp at hn
    | some i =>
      rw [word_cons, letter_some]
      by_cases h : l = []
      · rw [h, word_nil, mul_one]; exact .step i
      exact (Rolls.step i).mul (ih (List.length_pos_iff.mpr h) (by simpa using hn))

lemma rolls_drum (D : ι → End ℤ_[p] H) {k : ℕ} (hk : 0 < k) (i j l : ι) :
    Rolls D (drum (ink D) (stud i k) (stud j k) (stud l k)) := by
  have h (a b c : ι) : Rolls D (ink D (stud a k + stud b k + stud c k)) := by
    apply Rolls.of_word
    · simp; omega
    · simp [stud, Multiset.mem_replicate]
  exact .add (.sub (.add (.add (h i i i) (h j j j)) (h l l l))
    (.add (.add (h i i j) (h j j l)) (h l l i))) (h i j l)

variable {k : ℕ} {r : Multiset (Option ι)}

lemma drum_vanish (i j l : ι) (gr : Grade D) (lock : Locked D E k)
    (hx : Cool D (4*k+r.card+1) x)
    (tails : ∀ t, ink D (stud t k + r) x ∈ E)
    (z : drum (ink D) (stud i k) (stud j k) (stud l k) x = 0) :
    ink D (stud i (4*k) + r) x = 0 := by
  let s (t : ι) := stud t k
  let F (u) := ink D (u+r) x
  have fuse (a b c t) :
      ink D (s a + s b + s c) (ink D (s t + r) x) =
        F (s a + s b + s c + s t) := by
    rw [gr.fuse hx _ _ (by simp only [s, stud_card, Multiset.card_add]; omega),
      ← add_assoc]
  have rel (b t) : F (s i+s i+s b + s t) = F (s i+s b+s b + s t) := by
    rw [← fuse, ← fuse]
    exact lock _ (tails t)
      ((hx.tint _).mono (by rw [Multiset.card_add, stud_card]; omega)) i b
  rw [show 4*k = k+k+k+k by omega, stud_add, stud_add, stud_add]
  change F (s i + s i + s i + s i) = 0
  rw [← drum_fourth F (s i) (s j) (s l) (rel j i) (rel j j) (rel l l) (rel j l)]
  have fuse' (a b c) :
      ink D (s i + r) (ink D (s a + s b + s c) x) =
        F (s a + s b + s c + s i) := by
    rw [gr.fuse hx _ _ (by simp only [s, stud_card, Multiset.card_add]; omega),
      add_comm (s i + r), ← add_assoc]
  change drum (ink D) (s i) (s j) (s l) x = 0 at z
  have := congrArg (ink D (s i+r)) z
  simpa only [drum, LinearMap.add_apply, LinearMap.sub_apply, map_zero, map_add,
    map_sub, fuse'] using this

end OAI.NumberTheory.RankCircuits.XL.Iw
