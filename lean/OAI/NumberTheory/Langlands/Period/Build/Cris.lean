module

public import OAI.NumberTheory.Langlands.Period.Build.DR
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog

/-!
# Realizing the crystalline ring

Invert t in the all-plus ring. Extend algebra maps and automorphisms.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

namespace Loc

variable {k A S B : Type} [Field k] [CommRing A] [CommRing S] [CommRing B]
    [Algebra k A] [Algebra k S] [Algebra k B] [Algebra A S] [IsScalarTower k A S]
    (u : A) [IsLocalization.Away u S]

include A u

local notation "i" => algebraMap A S

private theorem ext (f g : S →ₐ[k] B) (h : ∀ x, f (i x) = g (i x)) :
    f = g :=
  IsLocalization.algHom_ext (Submonoid.powers u) (AlgHom.ext h)

variable (S)

private theorem lift (f : A →ₐ[k] B) (h : IsUnit (f u)) :
    ∃ F : S →ₐ[k] B, ∀ x, F (i x) = f x := by
  have hu : ∀ y : Submonoid.powers u, IsUnit (f y) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (f (u ^ n))
    rw [map_pow]
    exact h.pow n
  exact ⟨IsLocalization.liftAlgHom hu, IsLocalization.lift_eq hu⟩

private theorem endo (f : A →ₐ[k] A) {c : k} (hc : c ≠ 0) (hf : f u = c • u) :
    ∃ F : S →ₐ[k] S, ∀ x, F (i x) = i (f x) := by
  refine lift S u ((IsScalarTower.toAlgHom k A S).comp f) ?_
  rw [AlgHom.comp_apply, hf, map_smul, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hc).map _).mul (IsLocalization.Away.algebraMap_isUnit u)

private theorem auto (f : A ≃ₐ[k] A) {c : k} (hc : c ≠ 0) (hf : f u = c • u) :
    ∃ F : S ≃ₐ[k] S, ∀ x, F (i x) = i (f x) := by
  obtain ⟨F,hF⟩ := endo S u f.toAlgHom hc hf
  have hg : f.symm u = c⁻¹ • u :=
    f.injective (by rw [f.apply_symm_apply, map_smul, hf, inv_smul_smul₀ hc])
  obtain ⟨G,hG⟩ := endo S u f.symm.toAlgHom (inv_ne_zero hc) hg
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
  · exact ext u _ _ (fun x => by simp [hF, hG])
  · exact ext u _ _ (fun x => by simp [hF, hG])

end Loc

open FF

variable [Theory] [Theta] {p : ℕ} [Fact p.Prime]

local notation "k" => ℚ_[p]
local notation "A" => Bt p (Cp p) Region.allPlus
local notation "r" => B.res p (Tilt p (Cp p)) Region.unit.le_allPlus
local notation "u" => FF.t p (Cp p) Region.allPlus
local notation "χ" => cycloQ ℚ_[p] p
local notation "φ" => B.frob p (Tilt p (Cp p))

/-- Witness for the crystalline part of the model and realization. -/
public structure CrPack (D : DRPack p) where
  C : Type
  [ring : CommRing C]
  [alg : Algebra k C]
  [act : MulSemiringAction (Gp p) C]
  [comm : SMulCommClass (Gp p) k C]
  phi : C ≃ₐ[k] C
  i : A →ₐ[k] C
  j : C →ₐ[k] D.dr
  isUnit_t : IsUnit (i u)
  clear (x : C) : ∃ (n : ℕ) (a : A), i a = i u ^ n * x
  map (x : A) : j (i x) = algebraMap _ _ (D.circle (r x))
  smul_i (g : Gp p) (x) : g • i x = i (g • x)
  phi_i (x) : phi (i x) = i (φ x)
  smul_j (g : Gp p) (x) : g • j x = j (g • x)
  smul_phi (g : Gp p) (x) : g • phi x = phi (g • x)

namespace CrPack

public section

attribute [instance] ring alg act comm

variable {D : DRPack p} (P : CrPack D)

abbrev t : P.C := P.i u

theorem smul_t (g : Gp p) : g • P.t = χ g • P.t := by
  rw [t, P.smul_i, FF.smul_t, map_smul]

theorem phi_t [TLaws] : P.phi P.t = p * P.t := by
  rw [t, P.phi_i, frob_t, map_mul, map_natCast]

theorem map_t [TLaws] : P.j P.t = algebraMap _ _ D.plus_t := by
  rw [t, P.map, res_t, D.circle_t]

end

private theorem pack [TLaws] (D : DRPack p) (S : Type)
    [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [IsLocalization.Away u S] : Nonempty (CrPack D) := by
  let i := IsScalarTower.toAlgHom k A S
  -- Transfer action.
  have hact (g : Gp p) : ∃ v : S →ₐ[k] S, ∀ x, v (i x) = i (g • x) :=
    Loc.endo S u (MulSemiringAction.toAlgHom k A g) (cycloQ_ne_zero p g) (FF.smul_t g)
  choose s hs using hact
  have s1 : ∀ x, s 1 x = x := DFunLike.congr_fun (Loc.ext u _ (AlgHom.id k S) fun x =>
    (hs _ x).trans (by rw [one_smul]; rfl))
  have sm g h : ∀ x, s (g*h) x = s g (s h x) := by
    refine DFunLike.congr_fun (Loc.ext u _ ((s g).comp (s h)) fun x => ?_)
    change s (g*h) (i x) = s g (s h (i x))
    rw [hs, hs, hs, mul_smul]
  let := action s s1 sm
  let := action_comm s s1 sm
  -- Frobenius.
  have hp : (p : k) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨F,hF⟩ := Loc.auto S u (φ) hp (by rw [frob_t, Algebra.smul_def, map_natCast])
  change ∀ x, F (i x) = i (φ x) at hF
  -- Map into de Rham ring.
  let f := (IsScalarTower.toAlgHom k D.plus D.dr).comp (D.circle.comp (r))
  let := D.fraction
  have hu : IsUnit (f u) := by
    change IsUnit (algebraMap D.plus D.dr (D.circle (r u)))
    rw [res_t, D.circle_t]
    exact isUnit_iff_ne_zero.mpr D.dvr.map_ne_zero
  obtain ⟨j,hj⟩ := Loc.lift S u f hu
  change ∀ x, j (i x) = algebraMap _ _ (D.circle (r x)) at hj
  refine ⟨{
    C := S
    phi := F
    i := i
    j := j
    isUnit_t := IsLocalization.Away.algebraMap_isUnit (S := S) u
    clear := ?_
    map := hj
    smul_i := hs
    phi_i := hF
    smul_j := ?_
    smul_phi := ?_
  }⟩
  · intro x
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj u x
    exact ⟨n,a,h.symm.trans (mul_comm ..)⟩
  · intro g
    refine DFunLike.congr_fun (Loc.ext u
      ((MulSemiringAction.toAlgHom k D.dr g).comp j) (j.comp (s g)) fun x => ?_)
    change g • j (i x) = j (s g (i x))
    rw [hs, hj, hj, D.smul_plus, D.smul_circle, B.res_smul]
  · intro g
    refine DFunLike.congr_fun (Loc.ext u
      ((s g).comp F.toAlgHom) (F.toAlgHom.comp (s g)) fun x => ?_)
    change s g (F (i x)) = F (s g (i x))
    rw [hs, hF, hF, hs, B.frob_smul]

public theorem nonempty [TLaws] (D : DRPack p) : Nonempty (CrPack D) :=
  pack D (Localization.Away u)

end CrPack
end OAI.NumberTheory.Langlands.Period.Build
