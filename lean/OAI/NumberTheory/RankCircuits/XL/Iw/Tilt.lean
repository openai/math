module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Turns
public import OAI.NumberTheory.RankCircuits.XL.Iw.Grade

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

/-- Difference from identity lowers depth by m. -/
def Tilt (D : ι → End ℤ_[p] H) (m : ℕ) (f : End ℤ_[p] H) : Prop :=
  ∀ ⦃d x⦄, Cool D d x → Cool D (d-m) (f x - x)

lemma Tilt.apply (hf : Tilt D m f) (hx : Cool D d x) : Cool D d (f x) := by
  simpa using ((hf hx).mono (Nat.sub_le _ _)).add hx

lemma Tilt.mul (hf : Tilt D m f) (hg : Tilt D m g) : Tilt D m (f * g) :=
  fun _ _ hx => (hf (hg.apply hx)).trans (hg hx)

lemma Tilt.pow (hf : Tilt D m f) (n : ℕ) : Tilt D m (f ^ n) := by
  induction n with
  | zero =>
    intro d x _
    simp [End.one_apply]
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma tilt_pow (i) {k : ℕ} (hk : p.val ^ n ∣ k) : Tilt D (n+1) ((D i + 1) ^ k) := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_mul]
  exact Tilt.pow (fun _ _ hx => hx.shift_pow i n) m

lemma Spin.tilt (s : Spin W) (hp : 3 ≤ p.val) (letters : ∀ i, ∃ j, kPieces W i = D j)
    {u} (hu : u ∈ ball p (n+2)) : Tilt D (n+1) (W u) := by
  intro d x hx
  obtain ⟨v, hv, e⟩ := s.extract hp x hu
  have h (i) : Tilt D (n+1) (W (gen p i ^ v i)) := by
    obtain ⟨j, hj⟩ := letters i
    rw [map_pow, ← piece_add_one, hj]
    exact tilt_pow j (hv i)
  rw [e, genpow, map_mul, map_mul]
  exact ((h 0).mul (h 1)).mul (h 2) hx

lemma Spin.swap (s : Spin W) (hp : 3 ≤ p.val) (letters : ∀ i, ∃ j, kPieces W i = D j)
    (hx : Cool D d x) (i j) :
    Cool D (d-3)
      (kPieces W i (kPieces W j x) - kPieces W j (kPieces W i x)) := by
  have h := (s.tilt hp letters (n := 0) (Subgroup.mul_mem _ (gen_mem p j) (gen_mem p i))).apply
    (s.tilt hp letters (n := 2) (ball_swap (gen_mem p i) (gen_mem p j)) hx)
  rw [map_sub, ← End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, map_mul] at h
  convert h using 1
  simp only [kPieces, LinearMap.sub_apply, End.one_apply, map_sub, End.mul_apply]; abel

lemma Spin.grade (s : Spin W) (hp : 3 ≤ p.val) : Grade (kPieces W) :=
  fun _ _ hx i j => s.swap hp (fun k => ⟨k, rfl⟩) hx i j

lemma Diamonds.grade (h : Diamonds W J) (s : Spin W) (hp : 3 ≤ p.val) :
    Grade (gust W J) := by
  intro d x hx i j
  obtain c | ⟨a, b, rfl, rfl⟩ := h.split i j
  · rw [commute_value c x, sub_self]; exact cool_zero _ _
  · exact s.swap hp (fun k => ⟨.inl k, rfl⟩) hx a b

end OAI.NumberTheory.RankCircuits.XL.Iw
