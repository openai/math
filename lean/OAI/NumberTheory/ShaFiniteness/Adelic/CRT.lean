module

public import OAI.NumberTheory.ShaFiniteness.Pad.Dense
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Place.Weak
import OAI.NumberTheory.ShaFiniteness.Adelic.Modulus
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
# Adelic approximation

One may prescribe local scalars at one representative `Pad` at each finite
place over the primes in a finite set, with explicit archimedean cost.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open Filter
namespace OAI.NumberTheory.ShaFiniteness

variable {p : Nat.Primes}

abbrev padV (K : Amb) (e : Pad p) : AbsoluteValue K ℝ :=
  padAV (padRes K e)

/-- Select one representative per absolute value. -/
def IsRep (K : Amb) (e : Pad p) : Prop :=
  ∃ v : Set.range (padV K (p := p)), e = Classical.choose v.property

theorem exists_rep (K : Amb) (e : Pad p) :
    ∃ e' : Pad p, IsRep K e' ∧ ∀ z ∈ K, ‖e z‖ = ‖e' z‖ := by
  let v : Set.range (padV K (p := p)) := ⟨_, e, rfl⟩
  refine ⟨_, ⟨v, rfl⟩, fun z hz => ?_⟩
  exact congrArg (fun a : AbsoluteValue K ℝ => a ⟨z,hz⟩) (Classical.choose_spec v.property).symm

theorem IsRep.unique {K : Amb} {e e' : Pad p} (he : IsRep K e) (he' : IsRep K e')
    (h : padV K e = padV K e') : e = e' := by
  obtain ⟨v,rfl⟩ := he
  obtain ⟨w,rfl⟩ := he'
  rw [Classical.choose_spec v.property, Classical.choose_spec w.property] at h
  cases Subtype.ext h
  rfl

theorem adelic_target (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) (f : ∀ p : Nat.Primes, Pad p → ℂ)
    (hf : ∀ p ∈ S, ∀ e, IsRep K e → f p e ∈ K ⊔ padQ e) :
    ∃ x : K,
      (∀ p ∈ S, ∀ e : Pad p, IsRep K e →
        ‖e (x - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p)) ∧
      (∀ p ∉ S, ∀ v : FinEmb K p, ‖v x‖ ≤ 1) ∧
      (∀ σ : Arch K, ‖σ x‖ ≤ exp (adelicCost K + ∑ p ∈ S, n p * log p.val)) := by
  classical
  have exists_y (p : Nat.Primes) (v : AbsoluteValue K ℝ) :
      ∃ y : K, p ∈ S → ∀ e : Pad p, IsRep K e → padV K e = v →
        ‖e (y - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p) := by
    by_cases hp : p ∈ S
    · by_cases he : ∃ e : Pad p, IsRep K e ∧ padV K e = v
      · obtain ⟨e,her,hev⟩ := he
        have ht : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
        obtain ⟨y,hy⟩ := padApprox K e (hf p hp e her)
          (show 0 < (p.val : ℝ)⁻¹ ^ (n p) by positivity)
        refine ⟨y,fun _ d hdr hdv => ?_⟩
        rw [hdr.unique her (hdv.trans hev.symm)]
        exact hy.le
      · exact ⟨0, fun _ d hdr hdv => (he ⟨d,hdr,hdv⟩).elim⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose y hy using exists_y
  let b : Place K → K := fun
    | .arch _ => 0
    | .fin ⟨p,v⟩ => if p ∈ S then y p (padAV v) else 0
  have hb : ∀ᶠ v in cofinite, b v = 0 := by
    rw [cofinite_place, cofinite_finPlace]
    have hs : ∀ᶠ p in cofinite, p ∉ S := by
      simp [eventually_cofinite]
    filter_upwards [hs] with p hp
    exact fun _ => ite_eq_right hp
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ|⟨p,v⟩) (τ|⟨q,w⟩) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have h' : p = q := FinPlace.prime_eq (v := ⟨p,v⟩) (w := ⟨q,w⟩)
        (by rw [show FinPlace.av ⟨p,v⟩ = FinPlace.av ⟨q,w⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      change padAV v = padAV w at h
      simp [b,h]
  let D := Divisor.arch (adelicCost K + ∑ p ∈ S, n p * log p.val) - modulus K S n
  have := placeAPI
  obtain ⟨x,-,hx⟩ := PlaceAPI.approx D (by simp [D, modulus_deg]) b hb hb'
  refine ⟨x, fun p hp e he => ?_, fun p hp v => ?_, fun σ => ?_⟩
  · rw [← sub_add_sub_cancel (x : ℂ) (y p (padV K e)) (f p e), map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ?_ (hy p _ hp e he rfl))
    specialize hx (.fin ⟨p,padRes K e⟩)
    simp only [b, D, Divisor.sub_apply, Divisor.arch_fin, modulus_fin, ite_eq_left hp, zero_sub] at hx
    rw [exp_neg, exp_nat_mul, exp_log (Nat.cast_pos.mpr p.property.pos), ← inv_pow] at hx
    exact hx
  · simpa [D,b,modulus_fin,hp] using hx (.fin ⟨p,v⟩)
  · simpa [D,b,modulus_arch] using hx (.arch σ)

end OAI.NumberTheory.ShaFiniteness
