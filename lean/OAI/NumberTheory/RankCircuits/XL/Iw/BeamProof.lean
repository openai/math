module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Bin
public import OAI.NumberTheory.RankCircuits.XL.Iw.Recover
public import OAI.NumberTheory.RankCircuits.XL.Iw.TintCoin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
local notation "O" => ℤ_[p]
local notation "G" => (ball p 2)
variable {n m d e : ℕ}

variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {x : H}
  {W : Kq p →* End ℤ_[p] H}

lemma Cool.ray (hx : Cool (kPieces W) d x) (i) (n : ℕ) :
    W (gen p i ^ n) x = ∑ k ∈ Finset.range d,
      n.choose k • ((kPieces W i) ^ k) x := by
  rw [map_pow, show W (gen p i) = kPieces W i + 1 from (sub_add_cancel ..).symm,
    addone_pow]
  rcases le_total (n+1) d with h|h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [cool_zero_iff.mp ((hx.iterate i k).mono (by omega)), smul_zero]

def See (W : Kq p →* End O H) (ℓ : H →ₗ[O] Divs p) (m : ℕ) (t : G → Kq p) : Prop :=
  ∀ ⦃d x⦄, Cool (kPieces W) d x → TintCoin m d (fun u => ℓ (W (t u) x))

lemma see_one (ℓ : H →ₗ[O] Divs p) : See W ℓ m (fun _ => 1) := by
  intro d x hx
  exact tint_const _ (by rw [map_one, End.one_apply, ← map_nsmul, hx.killed, map_zero])

lemma See.turn {ℓ : H →ₗ[O] Divs p} {t} (h : See W ℓ m t) (i)
    (v : G → ℕ) (hv : Pale m 1 (fun u => (v u : O))) :
    See W ℓ m (fun u => t u * gen p i ^ v u) := by
  intro d x hx
  simp only [map_mul, End.mul_apply, Cool.ray hx, map_sum, map_nsmul]
  refine tint_sum _ (fun k u =>
    (v u).choose k • ℓ (W (t u) (((kPieces W i) ^ k) x))) ?_
  intro k hk
  simpa only [Nat.sub_add_cancel (Finset.mem_range.mp hk).le] using
    (h (hx.iterate i k)).choose v hv k

lemma see_genpow (ℓ : H →ₗ[O] Divs p) (v : G → Fin 3 → ℕ)
    (hv : ∀ i, Pale m 1 (fun u => (v u i : O))) :
    See W ℓ m (fun u => genpow p (v u)) := by
  simpa only [genpow, one_mul] using
    (((see_one (W := W) ℓ).turn 0 _ (hv 0)).turn 1 _ (hv 1)).turn 2 _ (hv 2)

lemma see_all (hp : 3 ≤ p.val) (hs : ∃ n, FixedBall W n x)
    (hc : ∀ s, W (GL2.scalar s) x = x)
    (hx : Cool (kPieces W) d x) (ℓ : H →ₗ[O] Divs p) :
    TintCoin d d (fun u : G => ℓ (W u.val x)) := by
  obtain ⟨n, hn⟩ := hs
  choose v _ hv using fun u : G => prism_cover p hp (n+d) u.property
  let w (u : G) (i : Fin 3) := v u i.castSucc
  have wp (i) : Pale d 1 (fun u => (w u i : O)) :=
    pale_coords hp _ (fun u => ball_anti p (by omega) (hv u)) i.castSucc
  have e (u : G) : W u.val x = W (genpow p (w u)) x := by
    rw [(hn.mono (show n ≤ n+d+2 by omega)).eq_of (hv u),
      prism_eq_genpow p _ (w u) (fun i => rfl), map_mul, End.mul_apply, hc]
  simp only [e]
  exact see_genpow ℓ w wp hx

theorem beam : Beam where
  lift hp hs hc hx ℓ := by
    obtain ⟨P,deg,e⟩ := (see_all hp hs hc hx ℓ).lift
    exact ⟨P, deg.trans (by omega), fun u hu => e ⟨u,hu⟩⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
