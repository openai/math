module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Facet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open scoped Matrix

private lemma wild_vec (r : LRes p p) :
    ∃ v : Vec p, v ≠ 0 ∧ ∀ g ∈ wild p, r.rho g *ᵥ v = v := by
  let f := r.rho.toHomUnits
  let H := (wild p).map f
  let : MulAction H (Vec p) :=
    { smul := fun h v => h.val.val *ᵥ v
      one_smul := fun v => Matrix.one_mulVec v
      mul_smul := fun g h v => (Matrix.mulVec_mulVec v g.val.val h.val.val).symm }
  have h0 : (0 : Vec p) ∈ MulAction.fixedPoints H (Vec p) :=
    fun h => Matrix.mulVec_zero _
  have hc : Continuous f := by
    exact Units.continuous_iff.mpr ⟨r.continuous,r.continuous.comp continuous_inv⟩
  have pgrp : IsPGroup p H := wild_image_pro_p f hc

  have hd : (p : ℕ) ∣ Nat.card (Vec p) := by
    rw [Vec,Nat.card_fun,Thin.card_p,Nat.card_fin,sq]
    exact dvd_mul_right _ _
  obtain ⟨v,hv,ne⟩ := pgrp.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd h0
  exact ⟨v,ne.symm, fun g hg => hv ⟨f g,g,hg,rfl⟩⟩

private lemma wild_triang (r : LRes p p) (nt : ¬ r.Tame)
    (h : ∀ g ∈ wild p, r.rho g 0 0 = 1 ∧ r.rho g 1 0 = 0)
    (t : G p) : r.rho t 1 0 = 0 := by
  by_contra ne
  apply nt
  intro g hg
  obtain ⟨a,b⟩ := h g hg
  have d : r.rho g 1 1 = 1 := by
    have := pair_eq r b
    rwa [a,one_mul,ω_wild hg] at this
  let k := t⁻¹*g*t
  have hk : k ∈ wild p := by
    simpa only [k,inv_inv] using Subgroup.Normal.conj_mem inferInstance g hg t⁻¹
  have eq : r.rho g * r.rho t = r.rho t * r.rho k := by
    rw [← map_mul,← map_mul]
    dsimp [k]
    rw [mul_assoc t⁻¹, mul_inv_cancel_left]

  have c : r.rho g 0 1 = 0 := by
    have := entry_eq eq 0 0
    rw [mm,mm,a,one_mul,(h k hk).1,(h k hk).2,mul_one,mul_zero,add_right_inj] at this
    exact (mul_eq_zero.mp this).resolve_right ne
  ext i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact c
  · exact b
  · exact d

lemma done_wild (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r)
    (r : LRes p p) (nt : ¬ r.Tame) : HasChart r := by
  obtain ⟨v,ne,hv⟩ := wild_vec r
  obtain ⟨u,hu⟩ := align r ne
  let s : LRes p p := r.tilt u
  have hun := wild_triang s (fun h => nt ((r.tilt_tame u).mp h))
    (fun g hg => hu g 1 (by rw [one_smul,hv g hg]))
  exact HasChart.of_tilt r u (done_upper hp goal s (fun g _ => hun g) (hun _))

end OAI.NumberTheory.RankCircuits.XL.Pit
