module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bond
public import Mathlib.Algebra.Squarefree.Basic

/-! # Portable UFD induction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

/--
A factorization principle for a subring: prime-peeling induction,
where the inductive step may appeal recursively even upon dividing out
a higher power of the prime.
-/
structure Factored (R : Span F) : Prop where
  box : Box R
  peel (motive : F → Prop) (unit : ∀ x, UnitAt R x → motive x)
    (step : ∀ x ∈ R, x ≠ 0 → ∀ p ∈ R, p ≠ 0 → PrimeAt R (⌜p⌝ * R) →
      x ∈ ⌜p⌝ * R →
      (∀ k : ℕ, 0 < k → x / p ^ k ∈ R → motive (x / p ^ k)) →
      motive x) :
    ∀ x ∈ R, x ≠ 0 → motive x

lemma Factored.sealed (h : Factored R) : Sealed R := by
  refine ⟨h.box, ?_⟩
  rintro x ⟨d,nd,H⟩
  refine h.peel (fun d => (∀ k : ℕ, d * x ^ k ∈ R) → x ∈ R)
    ?_ ?_ d (by simpa using H 0) nd H
  · intro d u g
    silk [h.box, g 1, pow_one x]
  intro d hd nd p hp np prime dvd ih g
  have smaller (k : ℕ) : d / p * x ^ k ∈ R := by
    silk [g k, g (k + k), (d * x ^ k) * (d * x ^ k)]
  specialize ih 1 Nat.one_pos
  rw [pow_one] at ih
  exact ih (by simpa using smaller 0) smaller

variable {A : Type*} [CommRing A] (φ : A →+* F) {a b : A}

/-- Realize a subring in Silk by its image. -/
def imageSpan : Span F :=
  Span.ofPred (fun x => ∃ a, φ a = x)
    ⟨0,map_zero _⟩ (by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a-b, map_sub ..⟩)

lemma mem_imageSpan : x ∈ imageSpan φ ↔ ∃ a, φ a = x :=
  Span.mem_ofPred

lemma image_mem (a : A) : φ a ∈ imageSpan φ :=
  (mem_imageSpan φ).mpr ⟨a,rfl⟩

lemma box_imageSpan : Box (imageSpan φ) where
  one := Span.one_le.mpr (by simpa using image_mem φ 1)
  over := Span.mul_le.mpr (by
    simp only [mem_imageSpan]
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul ..⟩)

variable {φ} (inj : Function.Injective φ)
include inj

lemma image_dvd :
    φ b ∈ ⌜φ a⌝ * imageSpan φ ↔ a ∣ b := by
  simp [mem_atom_mul,mem_imageSpan,←map_mul,inj.eq_iff,dvd_def,eq_comm]

lemma image_unit :
    UnitAt (imageSpan φ) (φ a) ↔ IsUnit a := by
  rw [isUnit_iff_dvd_one, ←image_dvd inj, map_one]
  silk [box_imageSpan φ, image_mem φ a]

lemma image_radical (ha : IsRadical a) (hx : x ∈ imageSpan φ) :
    x ^ n ∈ ⌜φ a⌝ * imageSpan φ → x ∈ ⌜φ a⌝ * imageSpan φ := by
  obtain ⟨b,rfl⟩ := (mem_imageSpan φ).mp hx
  rw [←map_pow,image_dvd inj,image_dvd inj]
  exact ha n b

lemma image_prime (ha : Prime a) :
    PrimeAt (imageSpan φ) (⌜φ a⌝ * imageSpan φ) where
  box := box_imageSpan φ
  pocket := by silk [box_imageSpan φ, image_mem φ a]
  proper := by
    rw [Span.one_le, ←map_one φ, image_dvd inj]
    exact mt isUnit_iff_dvd_one.mpr ha.not_isUnit
  prime := by
    simp only [mem_imageSpan]
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [←map_mul,image_dvd inj,image_dvd inj,image_dvd inj]
    exact ha.dvd_or_dvd

theorem image_factored [UniqueFactorizationMonoid A] :
    Factored (imageSpan φ) where
  box := box_imageSpan φ
  peel P unit step x hx := by
    obtain ⟨a,rfl⟩ := (mem_imageSpan φ).mp hx
    clear hx
    refine wellFounded_dvdNotUnit.induction (C := fun a => φ a ≠ 0 → P (φ a)) a ?_
    intro a ih na
    by_cases u : IsUnit a
    · exact unit _ ((image_unit inj).mpr u)
    obtain ⟨p,q,dvd⟩ := WfDvdMonoid.exists_irreducible_factor u
      ((map_ne_zero_iff φ inj).mp na)
    have np := (map_ne_zero_iff φ inj).mpr q.prime.ne_zero
    refine step _ (image_mem φ a) na _ (image_mem φ p)
      np (image_prime inj q.prime) ((image_dvd inj).mpr dvd) ?_
    intro k hk h
    obtain ⟨b,e⟩ := (mem_imageSpan φ).mp h
    rw [←e]
    have nb : φ b ≠ 0 := by rw [e]; exact div_ne_zero na (pow_ne_zero _ np)
    refine ih b ⟨(map_ne_zero_iff φ inj).mp nb,p^k,
      mt (isUnit_pow_iff hk.ne').mp q.not_isUnit, inj ?_⟩ nb
    rw [map_mul,map_pow,e,div_mul_cancel₀ _ (pow_ne_zero _ np)]

end OAI.NumberTheory.RankCircuits.XL.Silk
