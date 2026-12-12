module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaTest
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Purity
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.Algebraization
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-! Generic extension and root power. -/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)
    (f : B →+* D.L) (F : Type) [CommRing F] [Algebra B F]

open LaurentSeries

lemma power (x : A →+* ℂ) (e : ℕ+) :
    (D.pow e).HasInertiaBoundAt ((D.toPow e).comp f) F x 1 ↔ D.HasInertiaBoundAt f F x e := by
  unfold HasInertiaBoundAt
  have cm n : ((D.pow e).mer x n).comp ((D.toPow e).comp f) = _ :=
    (RingHom.comp_assoc ..).symm.trans (congrArg (·.comp f) (D.mer_pow ..))
  conv_lhs => enter [n]; rw [cm]
  have c (n : ℕ+) : qUnit ((1 : ℕ) / (n : ℕ) : ℂ) =
      qUnit ((e:ℕ) / ((n * e : ℕ+):ℕ) : ℂ) := by
    simp [div_mul_eq_div_div_swap]
  constructor
  · intro h n p a
    let u : Sol ((D.mer x (n*e)).comp f) F :=
      ⟨(expand e).toRingHom.comp p.toRingHom,fun b => by
        change expand e (p _) = D.mer _ _ _
        rw [p.commutes,RingHom.comp_apply,mer_expand,mul_comm]⟩
    apply (expand e).injective
    have eq := h n u a
    change rescale _ (expand e _) = _ at eq
    rw [← wheelRoot_pow,PNat.one_coe,pow_one,rescale_expand,wheelRoot_pow] at eq
    exact eq
  · intro h n u a; rw [PNat.one_coe,c]; exact h _ _ _

lemma root_iff (e : ℕ+) :
    (D.pow e).Mild ((D.toPow e).comp f) F 1 ↔ D.Mild f F e := by
  simp_rw [Mild,power]

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

lemma regular : IsRegularRing D.R := IsRegularRing.of_smooth ℚ _

open OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

lemma generic (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ x : A →+* ℂ, RingHom.ker x = p := by
  have : p.IsPrime := hp.1.1
  obtain ⟨_,hw⟩ := exists_wide (algebraMap ℚ ℂ)
  obtain ⟨x,h⟩ := hw.exists_ker p
  exact ⟨_,h⟩

variable [Module.Finite B F]

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost

lemma exists_mild : ∃ e, D.Mild f F e := by
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  choose x hx using fun p : minimalPrimes A => generic p.1 p.2
  let s (p : minimalPrimes A) := (D.mer (x p) 1).comp f
  have : ∀ p, Finite (formalFiber (s p) F) := fun _ => finite_sol _
  let w p := spin (s p) F wheel
  refine ⟨⟨orderOf w, orderOf_pos w⟩,fun p hp => ⟨_,hx ⟨p,hp⟩,(D.mildAt_iff ..).mpr ?_⟩⟩
  exact congrFun (pow_orderOf_eq_one w) ⟨p,hp⟩

lemma heal [Algebra.Etale B F] (h : D.Mild f F 1) : D.Healed f F := by
  apply D.heal_of_dense f F {x | D.HasInertiaBoundAt f F x 1} _ (fun _ => id)
  intro a ha
  have : IsReduced A := isReduced_of_smooth ℚ A
  apply IsNilpotent.eq_zero
  change a ∈ (⊥ : Ideal A).radical
  rw [← Ideal.sInf_minimalPrimes]
  refine Ideal.mem_sInf.mpr fun p hp => ?_
  obtain ⟨x,rfl,hx⟩ := h p hp
  exact ha x hx

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab
