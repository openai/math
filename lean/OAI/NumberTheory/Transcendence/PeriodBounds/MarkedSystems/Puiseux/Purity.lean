module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaTest
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.IntegralTest
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Vertical
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Purity via differentiation of Puiseux series

When inertia is trivial on a dense set of realizations, the series there
are ordinary Laurent series. The integrality test then shows the transverse
derivation preserves the normalization, so vertical purity applies.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)
    (f : B →+* D.L) (F : Type) [CommRing F] [Algebra B F]

local notation "P" => D.Pull f F
local notation "ar" => algebraMap A D.R
local notation "rp" => algebraMap D.R P

def coordP : Unit → P := fun _ => rp D.w

def grad := ((rp).comp ar).partDeriv (D.coordP f F) ()

local notation "gradP" => D.grad f F

open Polynomial in
lemma chartR : (ar).FormalChart (fun _ : Unit => D.w) := by
  rw [IsScalarTower.algebraMap_eq A A[X] D.R]
  exact (RingHom.formallyEtale_algebraMap.mpr (.of_isLocalization (.powers D.d))).formalChart_polynomial X (by simp)

variable [Algebra.Etale B F]

local instance : Algebra.Etale D.R P := by
  have : Algebra.Etale D.R D.L := .of_isLocalizationAway D.w
  exact .comp D.R D.L _

lemma chartP : ((rp).comp ar).FormalChart (D.coordP f F) :=
  D.chartR.postcomp (RingHom.formallyEtale_algebraMap.mpr inferInstance)

lemma grad_w : gradP (rp D.w) = 1 :=
  ((D.chartP f F).partDeriv_coord () ()).trans (ite_eq_left rfl)

lemma grad_base (r : D.R) : ∃ r', gradP (rp r) = rp r' :=
  ⟨_,D.chartR.partDeriv_map (RingHom.id _) rp rfl (D.chartP f F) () r⟩

open LaurentSeries
open scoped PowerSeries

lemma eval_grad (x : A →+* ℂ) (u : Sol (D.mer x 1) P) (a : P) :
    derivative ℂ (u a) = u (gradP a) := by
  have base (r : D.R) :
      derivative ℂ (u (rp r)) = ↑(PowerSeries.derivative (R := ℂ) (D.jet x 1 r)) := by
    rw [IsScalarTower.algebraMap_apply D.R D.L P,u.commutes,mer_R]
    exact derivative_complex_coe _
  let t : ((rp).comp ar).Tangent u.toRingHom :=
    .mk (fun a => derivative ℂ (u a))
      (by simp)
      (by
        intro a b
        rw [map_mul,derivative_leibniz]
        change _ = u a * _ + u b * _
        ring)
      (by intro a; rw [RingHom.comp_apply,base,jet_base]; simp)
  have ht : t (D.coordP f F ()) = 1 := by
    change derivative ℂ (u (rp D.w)) = 1
    rw [base,jet_w]
    simp
  have h := (D.chartP f F).tangent_eq_sum t a
  rw [Fintype.sum_unique, ht, one_mul] at h
  exact h

open Series

lemma rep_one (x : A →+* ℂ) (h : D.HasInertiaBoundAt f F x 1)
    (p : formalFiber (D.mer x 1) P) :
    ∃ u : Sol (D.mer x 1) P, Rep p 1 u.toRingHom := by
  have fix : spin _ P (wheel ^ ((1 : ℕ+) : ℕ)) p = p := by
    apply (D.pullSol f F _).injective
    let q : formalFiber ((D.mer x 1).comp f) F := D.pullSol f F _ p
    change spin _ F (wheel ^ ((1 : ℕ+) : ℕ)) q = q
    rw [map_pow,(D.mildAt_iff f F x 1).mp h]
    rfl
  obtain ⟨u,r⟩ := (spin_pow_fixed generator_wheel _ p).mp fix
  have c := (Rep_branch _).mp ⟨_,r⟩
  refine ⟨⟨u,fun b => ?_⟩,r⟩
  rw [c,expand_one]

attribute [local instance] psAlg

lemma integral_grad (x : A →+* ℂ) (h : D.HasInertiaBoundAt f F x 1)
    (p : formalFiber (D.mer x 1) P) (a : P)
    (ha : IsIntegral ℂ⟦X⟧ (p a)) :
    IsIntegral ℂ⟦X⟧ (p (gradP a)) := by
  obtain ⟨u,r⟩ := D.rep_one f F x h p
  let j : ℂ⸨X⸩ →ₐ[ℂ⟦X⟧] Series ℂ := { send 1 with commutes' := fun _ => rfl }
  have val (b) : p b = j (u b) := (r b).symm
  rw [val,isIntegral_algHom_iff j j.injective] at ha ⊢
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  rw [← eval_grad,← hb]
  exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨_,(derivative_complex_coe b).symm⟩

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Module.Finite B F]

local notation "Cap'" => D.Cap f F

open RingHom

lemma etale_from_grad (fin : Module.Finite D.R Cap')
    (d : ∀ a : Cap', gradP a ∈ Cap') :
    Algebra.Etale D.R Cap' := by
  let : Algebra ℚ Cap' := Algebra.compHom _ (algebraMap ℚ D.R)
  let δ : (algebraMap ℤ Cap').Tangent (RingHom.id Cap') :=
    .mk (fun a => ⟨_,d a⟩)
      (fun _ _ => Subtype.ext (map_add ..))
      (fun _ _ => Subtype.ext ((gradP).leibniz ..))
      (fun n => Subtype.ext (by
        change gradP (algebraMap ℤ Cap' n : Cap') = 0
        simpa using (gradP).base (n : A)))
  let Dδ := Tangent.derivationEquiv ℤ Cap' Cap' δ
  have : Algebra.FormallyUnramified D.R Cap' := by
    apply unramified_vertical Dδ _ (algebraMap D.R _ D.w) _ P
    · intro a
      obtain ⟨b,h⟩ := D.grad_base f F a
      exact ⟨b,Subtype.ext h⟩
    · exact Subtype.ext (D.grad_w f F)
  have : IsNoetherianRing D.R := Algebra.FiniteType.isNoetherianRing ℚ _
  have : Algebra.FinitePresentation D.R Cap' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact etale_guard (Cap').toSubmodule.subtype Subtype.val_injective

public lemma heal_of_dense (s : Set (A →+* ℂ))
    (hs : ∀ a, (∀ x ∈ s, x a = 0) → a = 0)
    (h : ∀ x ∈ s, D.HasInertiaBoundAt f F x 1) :
    D.Healed f F := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ _
  obtain ⟨fin,t⟩ := D.integral_test s hs P
  exact ⟨fin,D.etale_from_grad f F fin fun a =>
    (t _).mpr (fun x hx p =>
      D.integral_grad f F x (h x hx) p a ((t _).mp a.2 x hx p))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab
