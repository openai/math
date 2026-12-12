module

public import Mathlib.RingTheory.Smooth.Fiber
import OAI.NumberTheory.Transcendence.PeriodRelations.MarkedPoints.Rescale
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal

/-!
# No vertical ramification tangent to a derivation

If a derivation transverse to the divisor lifts, unramifiedness away from
the divisor implies unramifiedness everywhere. The proof differentiates the
annihilator of the relative Kähler differentials while allowing the base
scalars to vary.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open KaehlerDifferential

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def Pair (T : Type) := T × T
noncomputable instance (T : Type) [AddCommGroup T] : AddCommGroup (Pair T) :=
  inferInstanceAs (AddCommGroup (T × T))

lemma vertical_step {k : Type} [CommRing k] [Algebra k S]
    (d : Derivation k S S)
    (hd : ∀ a : R, ∃ b, d (algebraMap R S a) = algebraMap R S b)
    (s : S) (hs : ∀ x : Ω[S⁄R], s • x = 0) (b : S) :
    d s • D R S b = 0 := by
  -- Twisted coefficient module: send b ↦ (db, d(∂b)).
  let M := Pair Ω[S⁄R]
  let : SMul S M := ⟨fun t x => (t • x.1, t • x.2 + d t • x.1)⟩
  let mk (a b : Ω[S⁄R]) : M := (a, b)
  have fst (a b : Ω[S⁄R]) : (mk a b).1 = a := rfl
  have snd (a b : Ω[S⁄R]) : (mk a b).2 = b := rfl
  have sp (t : S) (x : M) : t • x = mk (t • x.1) (t • x.2 + d t • x.1) := rfl
  have add (x y : M) : x + y = mk (x.1 + y.1) (x.2 + y.2) := rfl
  have zero : (0 : M) = mk 0 0 := rfl
  let : Module S M :=
    { one_smul := by intros; simp [sp, mk]; rfl
      mul_smul := by
        intro x y z
        simp [sp, fst, snd, ← mul_smul, mul_comm, add_smul, add_assoc]
      smul_zero := by intros; simp [sp, fst, snd, zero]
      smul_add := by intros; simp [sp, add, fst, snd]; congr 1; abel
      add_smul := by intros; simp [sp, add, fst, snd, add_smul]; congr 1; abel
      zero_smul := by intros; simp [sp, zero] }
  let := Module.compHom M (algebraMap R S)
  have : IsScalarTower R S M := ⟨fun a b c =>
    show (a • b) • c = algebraMap R S a • b • c by rw [← mul_smul, Algebra.smul_def]⟩
  let f (b : S) : M := mk (D R S b) (D R S (d b))
  have mul (x y) : f (x*y) = x • f y + y • f x := by
    rw [add, sp, sp]
    unfold f
    simp only [Derivation.leibniz, smul_eq_mul, map_add, fst, snd]
    congr 1
    abel
  have vanish (a : R) : f (algebraMap R S a) = 0 := by
    obtain ⟨x,h⟩ := hd a
    unfold f
    rw [h]
    simp [zero]
  let g : Derivation R S M := .mk'
    { toFun := f
      map_add' := by intros; rw [add]; simp [f, fst, snd]
      map_smul' := by
        intro r x
        rw [Algebra.smul_def, mul, vanish, smul_zero, add_zero]; rfl } mul
  have h : s • f b = 0 := by
    change s • g b = 0
    rw [← g.liftKaehlerDifferential_comp_D, ← map_smul, hs, map_zero]
  rw [sp] at h
  have : s • D R S (d b) + d s • D R S b = 0 := congrArg Prod.snd h
  rwa [hs, zero_add] at this

public lemma unramified_vertical {k : Type} [CommRing k] [Algebra k S]
    [Algebra ℚ S] [Algebra.FiniteType R S] (d : Derivation k S S)
    (hd : ∀ a : R, ∃ b, d (algebraMap R S a) = algebraMap R S b)
    (w : S) (hw : d w = 1)
    (L : Type) [CommRing L] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    [IsLocalization.Away w L] [Algebra.FormallyUnramified R L] :
    Algebra.FormallyUnramified R S := by
  have exists_ : ∃ n : ℕ, ∀ x : Ω[S⁄R], w^n • x = 0 := by
    obtain ⟨⟨_,n,rfl⟩, h⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule
      (.powers w) (map R R S L) .id 0 (Subsingleton.elim ..)
    rw [smul_zero] at h
    exact ⟨n, fun x => LinearMap.congr_fun h x⟩
  obtain ⟨n,h⟩ := exists_
  induction n with
  | zero =>
    simp only [pow_zero, one_smul] at h
    exact ⟨⟨fun a b => (h a).trans (h b).symm⟩⟩
  | succ n ih =>
    apply ih
    have e : LinearMap.lsmul S Ω[S⁄R] (w^n) = 0 := by
      apply Derivation.liftKaehlerDifferential_unique
      ext b
      have k0 := vertical_step d hd _ h b
      rw [Derivation.leibniz_pow, hw, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul,
        mul_smul] at k0
      have u : IsUnit (n.succ : S) := by
        rw [← map_natCast (algebraMap ℚ S)]
        exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)).map _
      exact u.smul_eq_zero.mp k0
    exact fun x => LinearMap.congr_fun e x

open scoped TensorProduct

public lemma etale_guard [Algebra ℚ R] [Algebra.Smooth ℚ R]
    [Algebra.FinitePresentation R S] [Algebra.FormallyUnramified R S]
    {M : Type} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (f : S →ₗ[R] M) (hi : Function.Injective f) :
    Algebra.Etale R S := by
  suffices Module.Flat R S by exact .of_formallyUnramified_of_flat
  apply Module.flat_of_isLocalized_maximal (S := R)
    (Mₚ := fun p _ => Localization.AtPrime p ⊗[R] S)
    (f := fun _ _ => TensorProduct.mk _ _ _ 1)
  intro p _
  let P := Localization.AtPrime p
  obtain ⟨_,_⟩ := Shared.normal_stalk_of_smooth ℚ p
  have : Module.IsTorsionFree P (P ⊗[R] S) :=
    (show Function.Injective (f.baseChange P) from
      Module.Flat.lTensor_preserves_injective_linearMap f hi).moduleIsTorsionFree
        (f.baseChange P) ((f.baseChange P).map_smul)
  have : Algebra.Etale P (P ⊗[R] S) :=
    OAI.NumberTheory.Transcendence.PeriodRelations.MarkedPoints.Rescale.etale_of_unramified
  exact Module.Flat.trans R P _

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
