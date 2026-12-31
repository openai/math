module

public import OAI.NumberTheory.Langlands.VClosed.VClosed
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Ideal.GoingDown

/-! Flat quasi-finite covers split over VClosed. -/

public section

namespace OAI.NumberTheory.Langlands.VClosed

open IsLocalRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

private lemma lift_generic [Algebra.QuasiFinite R B] [IsDomain R]
    [IsAlgClosed (FractionRing R)] (q : Ideal B) [q.IsPrime] (h : q.under R = ⊥) :
    ∃ f : B →ₐ[R] FractionRing R, ∀ b, f b = 0 → b ∈ q := by
  have inj : Function.Injective (algebraMap R q.ResidueField) := by
    rw [RingHom.injective_iff_ker_eq_bot, IsScalarTower.algebraMap_eq R B]
    change Ideal.comap (algebraMap R B) (RingHom.ker (algebraMap B q.ResidueField)) = _
    rw [q.ker_algebraMap_residueField]
    exact h
  let : Algebra (FractionRing R) q.ResidueField := (IsFractionRing.lift inj).toAlgebra
  have : IsScalarTower R (FractionRing R) q.ResidueField :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap inj x).symm
  have : Algebra.QuasiFinite (FractionRing R) q.ResidueField :=
    .of_restrictScalars R _ _
  have : Module.Finite (FractionRing R) q.ResidueField := .of_quasiFinite
  let g := (IsAlgClosed.lift : q.ResidueField →ₐ[FractionRing R] FractionRing R).restrictScalars R
  refine ⟨g.comp (IsScalarTower.toAlgHom R B _), fun b hb => ?_⟩
  rwa [← q.ker_algebraMap_residueField, RingHom.mem_ker, ← (map_eq_zero g)]

private lemma lift_integer [IsDomain R] [ValuationRing R]
    (p : Ideal B) [p.IsPrime] (h : p.under R = maximalIdeal R)
    (f : B →ₐ[R] FractionRing R) (hf : ∀ b, f b = 0 → b ∈ p) (b : B) :
    ∃ a, algebraMap R (FractionRing R) a = f b := by
  by_cases hb : f b = 0
  · exact ⟨0, by rw [hb, map_zero]⟩
  rcases ValuationRing.isInteger_or_isInteger R (f b) with ok | ⟨r, hr⟩
  · exact ok
  have hr' : algebraMap R (FractionRing R) r = (f b)⁻¹ := hr
  have hu : IsUnit r := by
    by_contra hn
    have hm : r ∈ p.under R := by rw [h]; exact hn
    have hm' : algebraMap R B r * b ∈ p := p.mul_mem_right _ hm
    have hx : 1 - algebraMap R B r * b ∈ p :=
      hf _ (by rw [map_sub, map_one, map_mul, f.commutes, hr', inv_mul_cancel₀ hb, sub_self])
    have : 1 ∈ p := by simpa using p.add_mem hx hm'
    exact (inferInstance : p.IsPrime).ne_top ((Ideal.eq_top_iff_one p).mpr this)
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  apply_fun algebraMap R (FractionRing R) at ha
  rw [map_mul, map_one, hr', inv_mul_eq_one₀ hb] at ha
  exact ⟨a, ha.symm⟩

theorem lift [IsLocalRing R] [Module.Flat R B] [Algebra.QuasiFinite R B]
    (hR : VClosed R) (p : Ideal B) [p.IsPrime] (h : p.under R = maximalIdeal R) :
    ∃ g : B →ₐ[R] R, Ideal.comap g (maximalIdeal R) = p := by
  have := hR.domain
  have := hR.valuation
  have := hR.algClosed
  have : p.LiesOver (maximalIdeal R) := ⟨h.symm⟩
  obtain ⟨q, hqp, _, _⟩ := Ideal.exists_ideal_le_liesOver_of_le p (bot_le (a := maximalIdeal R))
  obtain ⟨f, hf⟩ := lift_generic q (q.over_def (⊥ : Ideal R)).symm
  choose g hg using lift_integer p h f (fun b hb => hqp (hf b hb))
  have inj := IsFractionRing.injective R (FractionRing R)
  refine ⟨{
    toFun := g
    map_one' := inj (by rw [hg, map_one, map_one])
    map_zero' := inj (by rw [hg, map_zero, map_zero])
    map_add' x y := inj (by rw [hg, map_add, map_add, hg, hg])
    map_mul' x y := inj (by rw [hg, map_mul, map_mul, hg, hg])
    commutes' x := inj (by rw [hg, f.commutes]; rfl)
  }, ?_⟩
  ext b
  change g b ∈ maximalIdeal R ↔ _
  rw [← h]
  have hm : b - algebraMap R B (g b) ∈ p :=
    hqp (hf _ (by rw [map_sub, f.commutes, hg, sub_self]))
  change algebraMap R B (g b) ∈ p ↔ _
  constructor
  · intro hb
    simpa using p.add_mem hm hb
  · intro hb
    simpa using p.sub_mem hb hm

end OAI.NumberTheory.Langlands.VClosed
