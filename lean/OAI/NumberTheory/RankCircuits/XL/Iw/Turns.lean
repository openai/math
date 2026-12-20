module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Wind
public import OAI.NumberTheory.RankCircuits.XL.Iw.Cadence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

lemma tangent_mul {u v : Kq p} (hu : u ∈ ball p m) (hv : v ∈ ball p n) (i) :
    (p.val : ℤ_[p]) ^ (m+n) ∣ entries (u*v) i - (entries u i + entries v i - entries 1 i) := by
  rw [pow_add]
  rw [iball_iff_dvd] at hu hv
  have h (i j k l) :=
    dvd_add (mul_dvd_mul (hu i) (hv j)) (mul_dvd_mul (hu k) (hv l))
  fin_cases i
  · convert h 0 0 1 2 using 1; simp [entries]; ring
  · convert h 0 1 1 3 using 1; simp [entries]; ring
  · convert h 2 0 3 2 using 1; simp [entries]; ring
  · convert h 2 1 3 3 using 1; simp [entries]; ring

lemma ball_swap {u v : Kq p} (hu : u ∈ ball p m) (hv : v ∈ ball p n) :
    (v*u)⁻¹ * (u*v) ∈ ball p (m+n) := by
  rw [irel_iff_dvd]
  intro i
  have b := tangent_mul hv hu i
  rw [Nat.add_comm n m, add_comm (entries v i)] at b
  simpa only [sub_sub_sub_cancel_right] using dvd_sub b (tangent_mul hu hv i)

lemma piece_add_one (W : Kq p →* End ℤ_[p] H) (i) :
    kPieces W i + 1 = W (gen p i) := sub_add_cancel ..

lemma Spin.period (s : Spin W) (hp : 3 ≤ p.val) :
    Period (kPieces W) n x ↔ FixedBall W (n+2) x := by
  simp [Period, s.fixed_iff hp, piece_add_one]

lemma Spin.cadence (s : Spin W) (hp : 3 ≤ p.val) : Cadence (kPieces W) := by
  intro n x hx i j
  rw [piece_add_one, ← map_pow]
  simp only [kPieces, LinearMap.sub_apply, End.one_apply, map_sub, sub_left_inj]
  rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
  exact ((s.period hp).mp hx).eq_of
    (ball_anti p (by omega) (ball_swap (gen_pow_mem p hp n i) (gen_mem p j)))

lemma Spin.cool (s : Spin W) (hp : 3 ≤ p.val) (x : H) : ∃ d, Cool (kPieces W) d x := by
  obtain ⟨m, hm⟩ := s.torsion x
  obtain ⟨n, hn⟩ := s.smooth x
  obtain ⟨d, hd⟩ := (s.cadence hp).bound m n
  exact ⟨d, hd x ⟨hm, (s.period hp).mpr (hn.mono (by omega))⟩⟩

lemma period_gust :
    Period (gust W J) n x ↔
      Period (kPieces W) n x ∧ (∀ i, (J i ^ (p.val ^ n)) x = x) := by
  simp [Period]

lemma Diamonds.central (h : Diamonds W J) (i j) :
    Commute (gust W J (.inr i)) (gust W J j) :=
  (h.commutes i j).sub_left (Commute.one_left _)

lemma commute_value (c : Commute f g) (x : H) : f (g x) = g (f x) := by
  rw [← End.mul_apply, c.eq]
  rfl

lemma Diamonds.split (h : Diamonds W J) (i j) :
    Commute (gust W J i) (gust W J j) ∨ (∃ a b, i = .inl a ∧ j = .inl b) := by
  cases i with
  | inr i => exact .inl (h.central i j)
  | inl i =>
    cases j with
    | inr j => exact .inl (h.central j _).symm
    | inl j => exact .inr ⟨i, j, rfl, rfl⟩

lemma Diamonds.cadence (h : Diamonds W J) (s : Spin W) (hp : 3 ≤ p.val) :
    Cadence (gust W J) := by
  intro n x hx i j
  obtain c | ⟨a, b, rfl, rfl⟩ := h.split i j
  · exact commute_value ((c.add_left (Commute.one_left _)).pow_left _) x
  · exact s.cadence hp (period_gust.mp hx).1 a b

end OAI.NumberTheory.RankCircuits.XL.Iw
