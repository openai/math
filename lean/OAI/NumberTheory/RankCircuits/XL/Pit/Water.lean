module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

/-- Descending weight filtration with p of weight (at least) 6. -/
structure Water (p : Nat.Primes) (R : Type) [CommRing R] [Algebra ℤ_[p] R] where
  atW : ℕ → Submodule ℤ_[p] R
  mono : Antitone atW
  mul {x y} {m n} : x ∈ atW m → y ∈ atW n → x*y ∈ atW (m+n)
  one : 1 ∈ atW 0
  pval : ((p : ℕ) : R) ∈ atW 6
  finite : (atW 0).FG

namespace Water
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] (I : Water p R)

instance : CoeFun (Water p R) (fun _ => ℕ → Submodule ℤ_[p] R) := ⟨atW⟩

variable {x y : R} {m n k : ℕ}

lemma fg (n : ℕ) : (I n).FG := I.finite.of_le (I.mono (Nat.zero_le _))

lemma down (hx : x ∈ I m) (le : n ≤ m := by omega) : x ∈ I n := I.mono le hx

lemma prod (hx : x ∈ I m) (hy : y ∈ I n) (le : k ≤ m+n := by omega) : x*y ∈ I k :=
  I.down (I.mul hx hy) le

lemma p_mul (hx : x ∈ I m) : 𝔭 p • x ∈ I (m+6) := by
  rw [Algebra.smul_def,𝔭,map_natCast]
  exact I.prod I.pval hx

lemma span (le : n ≤ m+6 := by omega) : ∀ x ∈ I m, 𝔭 p • x ∈ I n :=
  fun _ hx => I.down (I.p_mul hx) le

lemma sm (c : ℤ_[p]) (hx : x ∈ I m) : c • x ∈ I m := (I _).smul_mem c hx

lemma redzero {c : ℤ_[p]} (hc : 𝔯 p c = 0) (hx : x ∈ I m)
    (le : n ≤ m+6 := by omega) : c • x ∈ I n := by
  obtain ⟨b,rfl⟩ := red_dvd hc
  rw [mul_smul]
  exact I.span le _ (I.sm _ hx)

lemma cancel_two (ne : (2 : F p) ≠ 0) (h : 2*x ∈ I m) : x ∈ I m := by
  have u : IsUnit (2 : ℤ_[p]) := padic_unit_iff.mpr (by rwa [map_ofNat])
  rw [← map_ofNat (algebraMap ℤ_[p] R) 2,← Algebra.smul_def,← u.unit_spec] at h
  have := I.sm (↑(u.unit)⁻¹) h
  rwa [smul_smul,Units.inv_mul,one_smul] at this

variable [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]

lemma detect (hx : x ∈ I m) (le : n ≤ m+6)
    (h : ∀ s : Sight (I m) (I n), s.see x = 0) : x ∈ I n :=
  Sight.detect (I.fg _) (I.span le) hx h

lemma climb (n : ℕ) {σ : G p →* F p} {q} (probe : Probes σ q)
    (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    {y : G p → R} (cy : Continuous y) (hy : ∀ g, y g ∈ I 0)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ I n)
    (hit : ∀ i, y (q i) ∈ I n)
    (law : ∀ m < n, (∀ g, y g ∈ I m) → ∀ g h, diff r y g h ∈ I (m+1)) :
    ∀ g, y g ∈ I n := by
  suffices ∀ m ≤ n, ∀ g, y g ∈ I m from this n le_rfl
  intro m le
  induction m with
  | zero => exact hy
  | succ m ih =>
    have hi := ih (by omega)
    exact Sight.pass (I m) (I (m+1)) (I.fg _) (I.span (by omega)) probe r hr y cy hi
      (fun e => I.down (pinned e)) (fun i => I.down (hit i)) (law m le hi)

end Water
end OAI.NumberTheory.RankCircuits.XL.Pit
