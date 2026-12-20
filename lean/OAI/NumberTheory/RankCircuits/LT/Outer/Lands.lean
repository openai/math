module

public import OAI.NumberTheory.RankCircuits.LT.Base.Cycle
public import OAI.NumberTheory.RankCircuits.XL.Seed.Nest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Seed Filter Topology
open scoped Classical

/-- Land has denominator H at every embedding. -/
def Land (K : Type) [Field K] [NumberField K] (H : Subgroup GQ) : Prop :=
  ∀ a : Emb K, a.den = H

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable {H H' : Subgroup GQ}

lemma normal_conj (H : Subgroup GQ) [h : H.Normal] (g u : GQ) :
    u⁻¹ * g * u ∈ H ↔ g ∈ H := by
  rw [h.mem_comm_iff, mul_inv_cancel_left]

lemma land (H : Subgroup GQ) [H.Normal] (h : IsOpen (H : Set GQ)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), Land M H := by
  obtain ⟨M,f,n,a,e⟩ := Emb.nest H h
  refine ⟨M,f,n,fun b => ?_⟩
  obtain ⟨g,rfl⟩ := a.trans b
  ext
  rw [Emb.den_smul,e,normal_conj]

lemma rational : Land ℚ ⊤ := by
  intro a
  ext g
  refine iff_of_true ?_ trivial
  have : (g • a).hom = a.hom := Subsingleton.elim _ _
  exact Emb.ext (DFunLike.congr_fun this)

namespace Land

variable {p : Primes}

lemma deg (land : Land K H) (good : Good K p) (v : Spot K (some p)) (n : ℕ) :
    fr p ^ n ∈ H ↔ v.deg ∣ n := by
  obtain ⟨a,rfl⟩ := Spot.of_surjective v
  rw [← land a]
  exact good.fix_iff ..

lemma degree_one (land : Land K H) (good : Good K p) (v : Spot K (some p)) :
    v.deg = 1 ↔ fr p ∈ H := by
  simpa using (land.deg good v 1).symm

lemma degree_equal (land : Land K H) (good : Good K p) (v w : Spot K (some p)) :
    v.deg = w.deg := by
  apply Nat.dvd_antisymm
  · rw [← land.deg good v, land.deg good w]
  · rw [← land.deg good w, land.deg good v]

lemma split (upper : Land L H') (good : Good L p) (t : Flight K L) (v : Spot K (some p)) :
    t.Split v ↔ fr p ^ v.deg ∈ H' := by
  obtain ⟨a,rfl⟩ := Spot.of_surjective v
  obtain ⟨b,rfl⟩ := a.extend t.i
  rw [← upper b]
  exact t.split_iff_fix good b rfl

end Land

/-- Job at the level of Galois groups. -/
structure Jump (H H' : Subgroup GQ) (g : GQ) (d : ℕ) : Prop where
  prime : d.Prime
  sub : H' ≤ H
  mem : g ∈ H
  moves : g ∉ H'
  normalizes : ∀ z ∈ H', g⁻¹ * z * g ∈ H'
  period : g ^ d ∈ H'
  spans : ∀ h ∈ H, ∃ k : ℤ, h * g ^ k ∈ H'

namespace Jump

private def restrictHom : Deck L →* (L ≃+* L) where
  toFun t := t.toRingEquiv
  map_mul' _ _ := rfl
  map_one' := rfl

lemma flight {g : GQ} {d : ℕ} (j : Jump H H' g d)
    (lower : Land K H) {b : Emb L} (upper : b.den = H') :
    ∃ t : Flight K L, t.d = d ∧ b.comp t.job = g • b := by
  subst H'
  obtain ⟨σ,S⟩ := b.sends_exists g j.normalizes
  have e (x : L) : b (restrictHom σ x) = g (b x) := S.apply x
  let a := Classical.arbitrary (Emb K)
  obtain ⟨i,-⟩ := Emb.pull (show b.den ≤ a.den by rw [lower a]; exact j.sub)
  have low := lower (b.comp i)
  refine ⟨⟨d,j.prime,i, restrictHom σ,?_,?_⟩,rfl,Emb.ext e⟩
  · have : Fact d.Prime := ⟨j.prime⟩
    apply orderOf_eq_prime
    · rw [← map_pow,(S.pow d).ker.mpr j.period,map_one]
    intro z
    apply j.moves; exact (Emb.ext fun x => by simpa [z] using (e x).symm)
  · intro x
    constructor
    · intro hx
      have fix : g ∈ MulAction.stabilizer GQ (b x) :=
        (e x).symm.trans (congrArg b hx)
      have all (h : GQ) (hh : h ∈ H) : h (b x) = b x := by
        obtain ⟨k,m⟩ := j.spans h hh
        exact ((MulAction.stabilizer GQ (b x)).mul_mem_cancel_right (zpow_mem fix k)).mp
          (DFunLike.congr_fun m x)
      rw [← low, Emb.foreign] at all
      exact ⟨all.choose,b.injective all.choose_spec⟩
    · rintro ⟨y,rfl⟩
      exact b.injective ((e _).trans (DFunLike.congr_fun (low.symm ▸ j.mem) y))

lemma two (sub : H' ≤ H)
    (pair : ∀ a ∈ H, a ∉ H' → ∀ b ∈ H, b ∉ H' → a*b ∈ H')
    {g : GQ} (m : g ∈ H) (n : g ∉ H') :
    Jump H H' g 2 where
  prime := by decide
  sub := sub
  mem := m
  moves := n
  normalizes z hz := pair _ (H.mul_mem (H.inv_mem m) (sub hz))
    (fun e => n (H'.inv_mem_iff.mp ((H'.mul_mem_cancel_right hz).mp e))) g m n
  period := by rw [pow_two]; exact pair _ m n _ m n
  spans h hh := by
    by_cases e : h ∈ H'
    · exact ⟨0, by simpa⟩
    exact ⟨1, by rw [zpow_one]; exact pair _ hh e _ m n⟩

end Jump
end OAI.NumberTheory.RankCircuits.LT.Outer
