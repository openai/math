module

public import OAI.NumberTheory.RankCircuits.XL.Iw.K
public import OAI.NumberTheory.RankCircuits.XL.Iw.Depth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)

/-- Three augmentation operators. -/
def kPieces (i : Fin 3) : End ℤ_[p] H :=
  W (gen p i) - 1

/-- Fixed under congruence subgroup. -/
def FixedBall (n : ℕ) (x : H) : Prop := ∀ g ∈ ball p n, W g x = x

structure Spin : Prop where
  torsion (x : H) : ∃ n : ℕ, p.val ^ n • x = 0
  smooth (x : H) : ∃ n : ℕ, FixedBall W n x
  center (u : ℤ_[p]ˣ) (x : H) : W (GL2.scalar u) x = x

/-- Add commuting diamond differences. -/
def gust : Fin 3 ⊕ ι → End ℤ_[p] H :=
  Sum.elim (kPieces W) (fun i => J i - 1)

structure Diamonds : Prop where
  pair (i j) : Commute (J i) (J j)
  wheel (i g) : Commute (J i) (W g)

@[simp] lemma gust_inl (i) : gust W J (.inl i) = kPieces W i := rfl
@[simp] lemma gust_inr (i) : gust W J (.inr i) = J i - 1 := rfl

variable {W J} {n d : ℕ} {x y : H} {M : Submodule ℤ_[p] H}
  {δ : End ℤ_[p] H}

lemma FixedBall.mono (hx : FixedBall W n x) {m} (e : n ≤ m) : FixedBall W m x :=
  fun g hg => hx g (ball_anti p e hg)

lemma FixedBall.eq_of (hx : FixedBall W n x) {a b} (h : a⁻¹ * b ∈ ball p n) :
    W b x = W a x := by
  calc
    _ = W (a * (a⁻¹ * b)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, End.mul_apply, hx _ h]

lemma FixedBall.wheel (hx : FixedBall W n x) (g) : FixedBall W n (W g x) := by
  intro a ha
  rw [← End.mul_apply, ← map_mul]
  apply hx.eq_of
  rw [irel_iff_res]
  have : Kq.res p n a = 1 := ha
  rw [map_mul, this, one_mul]

lemma Spin.extract (s : Spin W) (hp : 3 ≤ p.val) (x : H)
    {g} (hg : g ∈ ball p (n+2)) :
    ∃ v : Fin 3 → ℕ, (∀ i, p.val ^ n ∣ v i) ∧ W g x = W (genpow p v) x := by
  obtain ⟨m, hm⟩ := s.smooth x
  obtain ⟨v, hv, u, hu⟩ := genpow_cover_deep p hp m hg
  refine ⟨v, hv, ?_⟩
  rw [mul_assoc] at hu
  have := (hm.mono (show m ≤ m+2 by omega)).eq_of hu
  rwa [map_mul, End.mul_apply, s.center] at this

lemma fix_pow (h : δ x = x) (m : ℕ) : (δ ^ m) x = x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, End.mul_apply, h, ih]

lemma Spin.fixed_iff (s : Spin W) (hp : 3 ≤ p.val) (n : ℕ) :
    FixedBall W (n+2) x ↔ ∀ i, (W (gen p i) ^ (p.val ^ n)) x = x := by
  refine ⟨fun h i => by rw [← map_pow]; exact h _ (gen_pow_mem p hp n i), ?_⟩
  intro h g hg
  obtain ⟨v, hv, e⟩ := s.extract hp x hg
  have hg' (i) : W (gen p i ^ v i) x = x := by
    obtain ⟨t, ht⟩ := hv i
    rw [map_pow, ht, pow_mul]; exact fix_pow (h i) t
  rw [e]
  simp only [genpow, map_mul, End.mul_apply, hg']

lemma kPieces_zero (i) :
    kPieces W i x = 0 ↔ W (gen p i) x = x := sub_eq_zero

lemma Spin.one (s : Spin W) (hp : 3 ≤ p.val) :
    Cool (kPieces W) 1 x ↔ p.val • x = 0 ∧ FixedBall W 2 x := by
  rw [cool_one_iff', s.fixed_iff hp 0]
  simp only [kPieces_zero, pow_zero, pow_one]

lemma gust_one :
    Cool (gust W J) 1 x ↔ Cool (kPieces W) 1 x ∧ ∀ i, J i x = x := by
  simp [cool_one_iff', End.one_apply, sub_eq_zero, and_assoc]

lemma Cool.shed (hx : Cool (gust W J) d x) : Cool (kPieces W) d x := by
  refine hx.transfer Eq rfl (fun h => h.symm) (fun h => congrArg _ h) ?_
  rintro _ _ rfl i
  exact Or.inr ⟨.inl i, rfl⟩

lemma commute_pieces (h : ∀ g, Commute δ (W g)) (i) : Commute δ (kPieces W i) :=
  (h _).sub_right (Commute.one_right δ)

lemma commute_gust (hw : ∀ g, Commute δ (W g)) (hj : ∀ i, Commute δ (J i))
    (i) : Commute δ (gust W J i) := by
  cases i with
  | inl i => exact commute_pieces hw i
  | inr i => exact (hj i).sub_right (Commute.one_right δ)

lemma Diamonds.commutes (h : Diamonds W J) (i j) : Commute (J i) (gust W J j) :=
  commute_gust (h.wheel i) (h.pair i) j

lemma Diamonds.keep (h : Diamonds W J) (i) (hx : J i x = x) (j) :
    J i (gust W J j x) = gust W J j x := by
  rw [← End.mul_apply, (h.commutes i j).eq, End.mul_apply, hx]

lemma Cool.blow (hx : Cool (kPieces W) d x) (h : Diamonds W J) (fix : ∀ i, J i x = x) :
    Cool (gust W J) d x := by
  refine hx.transfer (fun x y => x = y ∧ ∀ i, J i y = y) ⟨rfl, fix⟩ (fun h => h.1.symm) ?_ ?_
  · rintro _ _ ⟨rfl, hx⟩
    exact ⟨rfl, fun i => by rw [map_nsmul, hx]⟩
  · rintro _ _ ⟨rfl, hx⟩ (j|j)
    · exact Or.inr ⟨j, rfl, fun i => h.keep i (hx i) _⟩
    · exact Or.inl (sub_eq_zero.mpr (hx j))

lemma holds_pieces (hw : ∀ g, ∀ ⦃x⦄, x ∈ M → W g x ∈ M) : Holds (kPieces W) M :=
  fun _ _ hx => M.sub_mem (hw _ hx) hx

lemma holds_gust (hw : ∀ g, ∀ ⦃x⦄, x ∈ M → W g x ∈ M)
    (hj : Holds J M) : Holds (gust W J) M := by
  rintro (i|i) x hx
  · exact holds_pieces hw i hx
  · exact M.sub_mem (hj i hx) hx

end OAI.NumberTheory.RankCircuits.XL.Iw
