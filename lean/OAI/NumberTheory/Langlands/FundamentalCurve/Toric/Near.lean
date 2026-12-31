module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Forms
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas

/-!
# Jet/bracket calculus in annihilator ideals

The basic operation is composing two projective coincidence
tests (“near”) of nilpotence depths n and m, giving depth n+m−1.
This has to account for the irrelevant ideal at the intervening
pair of coordinates. The same lemma gives transverse interpolation
and quantitative chordal contact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

variable {R : Type} [CommRing R] {n m k : ℕ} {I J L : Ideal R}

-- Adapted from Mathlib's Ideal.sup_pow_add_le_pow_sup_pow
lemma two_colors (hI : I ^ n ≤ L) (hJ : J ^ m ≤ L) (hk : n + m ≤ k + 1) :
    (I ⊔ J) ^ k ≤ L := by
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i _
  refine Ideal.mul_le_left.trans ?_
  by_cases h : i < n
  · exact Ideal.mul_le_right.trans ((Ideal.pow_le_pow_right (by omega : m ≤ k - i)).trans hJ)
  · exact Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right (le_of_not_gt h)).trans hI)

/-- Irrelevant ideal. -/
def irr (u : R × R) : Ideal R := Ideal.span {u.1, u.2}

lemma irr_le {u : R × R} : irr u ≤ I ↔ u.1 ∈ I ∧ u.2 ∈ I := by
  simp [irr, Ideal.span_le, Set.insert_subset_iff]

lemma irr_mul_det (u v w : R × R) :
    irr v * Ideal.span {detB u w} ≤ irr (detB u v, detB v w) := by
  let L := irr (detB u v, detB v w)
  obtain ⟨h₁, h₂⟩ : detB u v ∈ L ∧ detB v w ∈ L := irr_le.mp le_rfl
  change Ideal.span _ * _ ≤ L
  rw [Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hb
  change a * detB u w ∈ L
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · rw [show v.1 * detB u w = w.1 * detB u v + u.1 * detB v w by unfold detB; ring]
    exact L.add_mem (L.mul_mem_left _ h₁) (L.mul_mem_left _ h₂)
  · obtain rfl := Set.mem_singleton_iff.mp ha
    rw [show v.2 * detB u w = w.2 * detB u v + u.2 * detB v w by unfold detB; ring]
    exact L.add_mem (L.mul_mem_left _ h₁) (L.mul_mem_left _ h₂)

lemma irr_pow_le {a b : R} (ha : a ^ n ∈ I) (hb : b ^ m ∈ I) (hk : n + m ≤ k + 1) :
    irr (a, b) ^ k ≤ I := by
  simpa only [irr, Ideal.span_insert] using
    (two_colors (I := Ideal.span {a}) (J := Ideal.span {b})
      (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
      (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]) hk)

/-- Projective coincidence modulo nilpotence index k. -/
def Near (I : Ideal R) (u v : R × R) (k : ℕ) : Prop := detB u v ^ k ∈ I

variable {u v w : R × R}

lemma Near.flip (hu : Near I u v n) : Near I v u n := by
  rw [Near, show detB v u = -1 * detB u v by unfold detB; ring, mul_pow]
  exact I.mul_mem_left _ hu

lemma Near.join (hu : Near I u v n) (hv : Near I v w m) (hk : n + m ≤ k + 1)
    {r : R} (hr : r ∈ irr v ^ k) :
    r * detB u w ^ k ∈ I := by
  have h := Ideal.pow_right_mono (irr_mul_det u v w) k
  rw [mul_pow, Ideal.span_singleton_pow] at h
  apply h.trans (irr_pow_le hu hv hk)
  exact Ideal.mul_mem_mul hr (Ideal.subset_span rfl)

lemma Near.trans (hu : Near I u v n) (hv : Near I v w m)
    (h : irr v = ⊤) (hk : n + m ≤ k + 1) : Near I u w k := by
  simpa only [one_mul, Near] using hu.join hv hk (r := 1)
     (by rw [h, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]; trivial)

lemma Near.mono (hu : Near I u v n) (hn : n ≤ m) : Near I u v m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Near, pow_add]
  exact I.mul_mem_right _ hu

lemma Near.frob {q d : ℕ} (hu : Near I u v n)
    (hq : q.Prime) (hv : (q : R) ^ d ∈ I) (hm : n ≤ q * m)
    (hk : m + d ≤ k + 1) :
    Near I (u ^ q) (v ^ q) k := by
  let a := detB u v
  let b := u.1 * v.2
  obtain ⟨r, hr⟩ := (Commute.all a b).exists_add_pow_prime_eq hq
  have he : detB (u ^ q) (v ^ q) = a ^ q + q * (a * b * r) := by
    rw [show detB (u ^ q) (v ^ q) = (a + b) ^ q - b ^ q by
      simp [a, b, detB, mul_pow], hr]
    ring
  rw [Near, he]
  refine I.add_pow_mem_of_pow_mem_of_le ?_ ?_ hk
  · rw [← pow_mul]
    exact hu.mono hm
  · rw [mul_pow]
    exact I.mul_mem_right _ hv

lemma irr_pow_pair (v : R × R) (q : ℕ) :
    irr v ^ (2 * q) ≤ irr (v ^ q) := by
  obtain ⟨h₁, h₂⟩ : (v ^ q).1 ∈ irr (v ^ q) ∧ (v ^ q).2 ∈ irr (v ^ q) := irr_le.mp le_rfl
  simpa using irr_pow_le (a := v.1) (b := v.2) (n := q) (m := q) h₁ h₂
    (by omega : q + q ≤ 2 * q + 1)

lemma map_irr {S : Type} [CommRing S] (σ : R →+* S) (u : R × R) :
    Ideal.map σ (irr u) = irr (pairMap σ u) := by
  simp only [irr, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rfl

lemma irr_top_of_det (h : IsUnit (detB u v)) : irr v = ⊤ := by
  obtain ⟨h₁, h₂⟩ := irr_le.mp (le_refl (irr v))
  exact Ideal.eq_top_of_isUnit_mem _ ((irr v).sub_mem
    ((irr v).mul_mem_left u.2 h₁) ((irr v).mul_mem_left u.1 h₂)) h

open AddMonoidAlgebra

variable {M N A B : Type} [AddCommMonoid M] [AddCommMonoid N]
    {a : A ↪ M} {b : B ↪ M} {T : Submodule R (A → R)}
    {x y z : R[M] × R[M]}

/-- Sufficient room in the remaining width to eliminate through a given pair. -/
def Covers (a : A ↪ M) (x : R[M] × R[M]) (k : ℕ) : Prop :=
  ∀ i, single (a i) 1 ∈ irr x ^ k

lemma covers_win (h : k + 1 ≤ n) : Covers (win n) (vars (R := R)) k := by
  intro i
  have he := range_win.mp (Set.mem_range_self (f := win n) i)
  generalize win n i = p at *
  obtain ⟨s, t⟩ := p
  rw [← vars_mono]
  have hst : k ≤ s + t := by simpa [← he, wt_apply] using h
  obtain ⟨h₁, h₂⟩ := irr_le.mp (le_refl (irr (vars (R := R))))
  apply Ideal.pow_le_pow_right hst
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h₁ _) (Ideal.pow_mem_pow h₂ _)

lemma Covers.pow {q : ℕ} (h : Covers a x (2 * q * k)) : Covers a (x ^ q) k := by
  intro i
  apply Ideal.pow_right_mono (irr_pow_pair x q) k
  rw [← pow_mul]
  exact h i

lemma Covers.left (h : Covers a x k) (t : B ↪ N) :
    Covers (a.prodMap t) (pairMap injL x) k := by
  rintro ⟨i, j⟩
  have e := Ideal.mem_map_of_mem (injL (N := N)) (h i)
  rw [Ideal.map_pow, map_irr, injL_single] at e
  have e' := Ideal.mul_mem_left _ (single (0, t j) 1) e
  simpa using e'

lemma Covers.right (h : Covers a x k) (t : B ↪ N) :
    Covers (t.prodMap a) (pairMap injR x) k := by
  rintro ⟨j, i⟩
  have e := Ideal.mem_map_of_mem (injR (M := N)) (h i)
  rw [Ideal.map_pow, map_irr, injR_single] at e
  have e' := Ideal.mul_mem_left _ (single (t j, 0) 1) e
  simpa using e'

lemma Near.through [Fintype B]
    (hx : Near (killsId a T) x y n) (hy : Near (killsId a T) y z m)
    (hk : n + m ≤ k + 1) (hf : Fits a b (detB x z ^ k)) (hc : Covers b y k) :
    Near (killsId a T) x z k := by
  apply hf.kills
  intro j
  have h := hx.join hy hk (hc j) 1
  rw [one_mul] at h
  exact h

lemma Fits.cst (a : A ↪ M) (r : R) : Fits a a (cst r) :=
  On.single (by simp)

lemma top_of_kills [Fintype A] (h : killsId a T = ⊤) : T = ⊤ := by
  apply top_unique
  intro v _
  have hv : (1 : R[M]) ∈ killsId a T := by rw [h]; trivial
  simpa only [mul_one, readW_writeW] using hv (writeW a v)

lemma transverse {T : Submodule R (Fin k → R)} (hk : 0 < k) (hd : IsUnit (detB u v))
    (hu : lin u ^ n ∈ killsId (win k) T) (hv : lin v ^ m ∈ killsId (win k) T)
    (he : n + m ≤ k) :
    T = ⊤ := by
  let g : R →+* R[PairN] := cst
  have h : Near (killsId (win k) T) (pairMap g u) (pairMap g v) (k - 1) := by
    refine Near.through (y := vars) (Near.flip hu) hv (by omega) ?_
      (covers_win (n := k) (by omega))
    rw [← detB_map, ← map_pow]
    exact Fits.cst ..
  rw [Near, ← detB_map] at h
  exact top_of_kills ((killsId _ T).eq_top_of_isUnit_mem h ((hd.map g).pow _))

lemma Near.from_contact {S : Type} [CommRing S] {σ : S →+* R} {p q : S × S}
    (hu : Near I u (pairMap σ p) n) (hi : irr p = ⊤)
    (hc : σ (detB p q ^ m) ∈ I) (he : n + m ≤ k + 1) :
    Near I u (pairMap σ q) k := by
  rw [map_pow, detB_map] at hc
  refine hu.trans hc ?_ he
  rw [← map_irr, hi, Ideal.map_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
