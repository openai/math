module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.NumberTheory.Transcendence.Geo.QC.TwistAction
import Mathlib.LinearAlgebra.LeftExact

/-!
# Internal Hom and twists

* Contravariant ihom preserves short exact sequences with VB quotient.
* Twisting can pass inside ihom.
* `LineBundle.negSum` for a sum of negative powers of L; the name
  refers to the indexing convention (integer shifts of either sign
  are allowed). Its ihom components are described by shift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}

namespace ModSh

lemma ShortExact.precomp {f : M.Hom N} {g : N.Hom P}
    (h : ShortExact f g) (hM : M.FP) (hN : N.FP) (hP : P.VB) (Q : ModSh R) :
    ShortExact (hN.precomp hP.fp Q g) (hM.precomp hN Q f) where
  inj x := (g x).lcomp_injective_of_surjective (h.surj x)
  exact x := LinearMap.exact_lcomp_of_exact_of_surjective (Q x) (h.exact x) (h.surj x)
  surj x := by
    have := (hP x).free
    obtain ⟨l,hl⟩ := (((h.exact x).split_tfae (h.inj x) (h.surj x)).out 1 2).mp
      ((g x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (h.surj x)))
    rintro (k : M x →ₗ[R x] Q x)
    refine ⟨k ∘ₗ l, ?_⟩
    change (k ∘ₗ l) ∘ₗ f x = k
    rw [LinearMap.comp_assoc,hl,LinearMap.comp_id]

/-- Id on stalks. -/
def FP.ihomTwist (h : M.FP) (N : ModSh R) (L : LineBundle R) :
    (h.ihom (N.twist L)).Equiv ((h.ihom N).twist L) where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt fun x _ hf ↦ by
    obtain ⟨u,hu⟩ := L.exists_frame x
    exact hu.twist_iff.mpr (h.regAt_ihom_iff.mpr fun s hs ↦
      hu.twist_iff.mp (h.regAt_ihom_iff.mp hf s hs))

@[simp]
lemma FP.ihomTwist_stalk (h : M.FP) (N : ModSh R) (L : LineBundle R) (x) :
    h.ihomTwist N L x = LinearEquiv.refl _ _ := rfl

end ModSh

namespace LineBundle
open ModSh

variable {ι : Type*} [Finite ι] (L : LineBundle R) (d : ι → ℤ)

abbrev negSum : ModSh R := pi (fun i ↦ L.powMod (-d i))

theorem vb_negSum : (L.negSum d).VB := VB.pi fun _ ↦ LineBundle.vb _

theorem fp_negSum : (L.negSum d).FP := (L.vb_negSum d).fp

/-- Shift on exchanging line twist for line internal-Hom. -/
def untwistToHom (M : ModSh R) (t u c : ℤ) (e : t+c = u) :
    (M.twistBy L u).Equiv ((L^(-c)).fp.ihom (M.twistBy L t)) where
  stalk x := (LinearMap.ringLmapEquivSelf _ _ (M x)).symm
  good := Sheets.map_of_regAt fun _ _ hs ↦ ((L^(-c)).fp.regAt_ihom_iff).mpr fun _ ha ↦
    smul_tw_regAt (M := M) L (d := -c) (t := u) (u := t) ha (by omega) hs

/-- i-th injection into Hom from a sum of powers. -/
def intoNegHom (M : ModSh R) (t : ℤ) (i : ι) (u : ℤ) (e : t+d i = u) :
    (M.twistBy L u).Hom ((L.fp_negSum d).ihom (M.twistBy L t)) :=
  ((L.fp_negSum d).precomp ((L^(-d i)).fp) _ (proj _ i)).comp
    (L.untwistToHom M t u (d i) e).toHom

@[simp]
lemma intoNegHom_apply (t i u e x) (s : M x) (a : ι → R x) :
    L.intoNegHom d M t i u e x s a = a i • s := rfl

variable [DecidableEq ι]

/-- i-th projection out of Hom. -/
def fromNegHom (M : ModSh R) (t : ℤ) (i : ι) (u : ℤ) (e : t+d i = u) :
    ((L.fp_negSum d).ihom (M.twistBy L t)).Hom (M.twistBy L u) :=
  (L.untwistToHom M t u (d i) e).symm.toHom.comp
    ((L^(-d i)).fp.precomp (L.fp_negSum d) _ (single (fun j ↦ L.powMod (-d j)) i))

@[simp]
lemma fromNegHom_apply (t i u e x) (f : (ι → R x) →ₗ[R x] M x) :
    L.fromNegHom d M t i u e x f = f (Pi.single i 1) := rfl

lemma negHom_decomp [Fintype ι] (t : ℤ) (u : ι → ℤ) (e : ∀ i, t + d i = u i)
    (n : ℤ) (z : ((L.fp_negSum d).ihom (M.twistBy L t)).H n) :
    (∑ i, (L.intoNegHom d M t i (u i) (e i)).H n ((L.fromNegHom d M t i (u i) (e i)).H n z)) = z := by
  apply Hom.H_decomp
  rintro x (f : (ι → R x) →ₗ[R x] M x)
  refine LinearMap.ext fun (a : ι → R x) ↦ ?_
  rw [LinearMap.sum_apply]
  change ∑ i, a i • f (Pi.single i 1) = f a
  simp_rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one, ← map_sum]
  exact congrArg f (funext fun i ↦ by rw [Finset.sum_apply]; exact Fintype.sum_pi_single ..)

end LineBundle
end OAI.NumberTheory.Transcendence
