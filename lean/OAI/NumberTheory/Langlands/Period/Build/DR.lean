module

public import OAI.NumberTheory.Langlands.PeriodRealization
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
import OAI.ArithmeticGeometry.Langlands.DVRHull.DVRHullExists
import OAI.ArithmeticGeometry.Langlands.DVRHull.DVRHullMap
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Field

/-!
# Realizing the de Rham ring

Complete the FF unit circle at the theta point, extend the Galois action
and embed the algebraic numbers by formal étaleness.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

section Action

variable {k G A : Type} [Field k] [Group G] [CommRing A] [Algebra k A]
    (f : G → A →ₐ[k] A) (h1 : ∀ x, f 1 x = x)
    (h2 : ∀ g g' x, f (g*g') x = f g (f g' x))

public abbrev action (h1 : ∀ x, f 1 x = x)
    (h2 : ∀ g g' x, f (g*g') x = f g (f g' x)) :
    MulSemiringAction G A where
  smul g := f g
  one_smul := h1
  mul_smul := h2
  smul_zero g := map_zero (f g)
  smul_one g := map_one (f g)
  smul_add g := map_add (f g)
  smul_mul g := map_mul (f g)

public theorem action_comm : letI := action f h1 h2; SMulCommClass G k A :=
  letI := action f h1 h2
  ⟨fun g => map_smul (f g)⟩

end Action

public theorem tower {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    letI := f.toRingHom.toAlgebra
    IsScalarTower k A B :=
  letI := f.toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)

open FF

variable [Theory] [Theta] (p : ℕ) [Fact p.Prime]

local notation "k" => ℚ_[p]
local notation "L" => QpBar p
local notation "C" => Cp p
local notation "A" => Bt p (Cp p) Region.unit
local notation "χ" => cycloQ ℚ_[p] p

/-- Witness for the de Rham part of the model and realization. -/
public structure DRPack extends DRData p where
  residue : plus →ₐ[k] C
  circle : A →ₐ[k] plus
  dvr : CompleteDVR residue plus_t
  fraction : IsFractionRing plus dr
  theta_bar (x : L) : residue (algebraMap _ _ x) = algebraMap _ _ x
  theta_smul (g : Gp p) (x : plus) : residue (g • x) = g • residue x
  smul_bar (g : Gp p) (x : L) :
    g • algebraMap _ plus x = algebraMap _ _ (g • x)
  smul_plus (g : Gp p) (x : plus) :
    g • algebraMap _ dr x = algebraMap _ _ (g • x)
  smul_t (g : Gp p) : g • plus_t = χ g • plus_t
  circle_t : circle (t ..) = plus_t
  theta_circle (x) : residue (circle x) = theta p _ x
  smul_circle (g : Gp p) (x) : g • circle x = circle (g • x)

namespace DRPack

variable {p} (H : DVRHull (theta p (Cp p)) (t p (Cp p) .unit))

private theorem bar : ∃ f : L →ₐ[k] H.O, ∀ x, H.res (f x) = algebraMap _ _ x := by
  have := Algebra.FormallyEtale.of_isSeparable k L
  have : IsAdicComplete (RingHom.ker H.res) H.O := by rw [H.dvr.ker]; exact H.dvr.adic
  let e := Ideal.quotientKerAlgEquivOfSurjective H.dvr.surjective
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k L C))
  exact ⟨f, fun x =>
    (congrArg e (DFunLike.congr_fun hf x)).trans (e.apply_symm_apply _)⟩

private theorem unique (f j : L →ₐ[k] H.O) (he : ∀ x, H.res (f x) = H.res (j x)) :
    f = j := by
  have := Algebra.FormallyEtale.of_isSeparable k L
  refine Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker H.res) ?_ ?_
  · rw [H.dvr.ker]
    refine le_bot_iff.mp fun x hx => H.dvr.sep (fun n => ?_)
    have := Submodule.mem_iInf _ |>.mp hx n
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  · intro x
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, he, sub_self]

variable (p) in
public theorem nonempty [TLaws] : Nonempty (DRPack p) := by
  obtain ⟨H⟩ := DVRHull.nonempty (θ := theta p (Cp p)) (t := t p (Cp p) .unit)
    ⟨theta_surjective, fun _ => theta_eq_zero_iff _⟩ t_ne_zero
  let r := t p C .unit
  -- Algebraic closure.
  obtain ⟨f, hf⟩ := bar H
  let j := (IsScalarTower.toAlgHom k H.O H.K).comp f
  let := f.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := tower f
  let := tower j
  let : IsScalarTower L H.O H.K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  -- Galois action.
  let s (g : Gp p) := MulSemiringAction.toAlgHom k A g
  have st (g) : s g r = χ g • r := FF.smul_t _
  have sd (g) : r ∣ s g r := by rw [st, Algebra.smul_def]; exact dvd_mul_left ..
  have sn (g) : H.ι (s g r) ≠ 0 := by
    rw [st, map_smul]
    exact smul_ne_zero (cycloQ_ne_zero p g) H.dvr.ne_zero
  have s1 : ∀ x, s 1 x = x := one_smul (Gp p)
  have sm g h x : s g (s h x) = s (g*h) x := (mul_smul g h x).symm
  let u (g) := H.map H (s g) (sd g)
  have u1 : ∀ x, u 1 x = x := H.map_id _ _ s1
  have um g h x : u (g*h) x = u g (u h x) :=
    Eq.symm (DVRHull.map_map _ _ (sm g h) x)
  let := action u u1 um
  let := action_comm u u1 um
  let v (g) := H.mapK H (s g) (sd g) (sn g)
  have v1 : ∀ x, v 1 x = x := H.mapK_id _ _ _ s1
  have vm g h x : v (g*h) x = v g (v h x) :=
    Eq.symm (DVRHull.mapK_mapK _ _ _ (sm g h) x)
  let := action v v1 vm
  let := action_comm v v1 vm
  have ur g x : H.res (u g x) = g • H.res x :=
    H.res_map _ _ _ (MulSemiringAction.toAlgHom k C g) (B.theta_smul g) x
  refine ⟨{
    plus := H.O
    plus_t := H.ι r
    dr := H.K
    residue := H.res
    circle := H.ι
    dvr := H.dvr
    fraction := inferInstance
    theta_bar := hf
    theta_smul := ur
    smul_bar := ?_
    smul_plus g := H.mapK_inc _ _ _ _
    smul_t := ?_
    circle_t := rfl
    theta_circle := H.res_ι
    smul_circle g := H.map_ι _ _ _
  }⟩
  · intro g x
    have : (u g).comp f = f.comp g.toAlgHom :=
      unique H _ _ fun a => by
        change H.res (u g (f a)) = H.res (f (g • a))
        rw [ur, hf, hf, Cp.smul_algebraMap]
    exact DFunLike.congr_fun this x
  · intro g
    exact (H.map_ι H (s g) (sd g) r).trans (by rw [st, map_smul])

end DRPack
end OAI.NumberTheory.Langlands.Period.Build
