/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Words

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Pattern

open scoped Classical
variable {K X I J C : Type} [Field K]

/-- Total weight of the active word. -/
def accent (w : I → ℕ) (s r : I → Prop) :=
  ∑ᶠ i, if s i ∧ r i then w i else 0

lemma accent_empty (w : I → ℕ) (r) :
    accent w (fun _ => False) r = 0 := by simp [accent]

lemma accent_next [Finite I] (w : I → ℕ) (s r) (i : I) (hi : ¬ s i) :
    accent w (fun j => j = i ∨ s j) r =
      (if r i then w i else 0) + accent w s r := by
  let := Fintype.ofFinite I
  simp only [accent,finsum_eq_sum_of_fintype]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => if s j ∧ r j then w j else 0)
        (Finset.mem_univ i)]
  simp [hi]
  exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

def stamp (x : I → X → K) (u : (I → Prop) → Prop) (r : I → Prop) : X → K :=
  if u r then word x r else 0

/-- Pages: patch fastest, high-book index slowest. -/
def score (c : X → C) (h : J → X → K) (x : I → X → K) (u : (I → Prop) → Prop) :=
  overlays h (overlays (stamp x u) (patches _ c))

private lemma word_swap [Finite I] {x y : I → X → K}
    (i : I) (h : ∀ j, j ≠ i → x j = y j) (one : y i = 1)
    (r : I → Prop) :
    word x r = (if r i then x i else 1) * word y r := by
  let := Fintype.ofFinite I
  simp only [word,finprod_eq_prod_of_fintype]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => if r j then y j else 1) (Finset.mem_univ i)]
  simp only [one,ite_self,one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [h _ (Finset.mem_erase.mp hj).1]

def slice (w : I → ℕ) (u : (I → Prop) → Prop) (s : I → Prop) (n : ℕ) (r : I → Prop) : Prop :=
  u r ∧ accent w s r = n

def through (i : I) (u : (I → Prop) → Prop) (r : I → Prop) : Prop := u r ∧ r i
def away (i : I) (u : (I → Prop) → Prop) (r : I → Prop) : Prop := u r ∧ ¬r i

lemma stamp_swap [Finite I] {x y : I → X → K}
    (i : I) (h : ∀ j, j ≠ i → x j = y j) (one : y i = 1)
    {w : I → ℕ} {s t : I → Prop} {d : ℕ}
    (shift : ∀ r, accent w t r = (if r i then d else 0) + accent w s r)
    (u : (I → Prop) → Prop) (n) (r : I → Prop) :
    stamp x (slice w u t n) r =
      stamp y (slice w (away i u) s n) r +
      (if d ≤ n then x i else 0) * stamp y (slice w (through i u) s (n-d)) r := by
  simp only [stamp,slice,through,away,shift,word_swap i h one r]
  by_cases m : r i
  · by_cases l : d ≤ n
    · have e : d + accent w s r = n ↔ accent w s r = n - d := by omega
      simp [m,l,e,mul_ite]
    · have e : d + accent w s r ≠ n := by omega
      simp [m,l,e]
  · simp [m]

end OAI.NumberTheory.RankCircuits.Spectral.Pattern
