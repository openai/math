module

public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # Polynomial coordinates for the ring of sections on an affine chart -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
universe u v
variable {X : Scheme.{u}} {U : X.Opens} {s : X.Raw}

/-- Section corresponding to a raw assignment on U. -/
def Corr (s : X.Raw) (t : Γ(X, U)) : Prop :=
  ∀ x hx, X.germOs U x hx t = s x

lemma of_section (t : Γ(X, U)) : Corr (X.rawOf U t) t :=
  fun _ hx => (X.rawOf_apply _ hx).symm

lemma Corr.reg {t : Γ(X, U)} (h : Corr s t) : X.RegOn U s :=
  fun _ hx => ⟨U, hx, t, fun _ hy => (h _ hy).symm⟩

lemma Corr.unique {t t' : Γ(X, U)} (h : Corr s t) (h' : Corr s t') : t = t' :=
  X.germOs_ext fun _ hx => (h _ hx).trans (h' _ hx).symm

lemma Corr.map {t : Γ(X, U)} (h : Corr s t)
    {Y : Scheme.{u}} (f : Y ⟶ X) (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    Corr (f.rawMap s) (f.appLE U V e t) := by
  intro x hx
  erw [Scheme.Hom.rawMap_apply, ← h (f x) (e hx), Scheme.Hom.mapOs_germOs]
  exact Y.germOs_res (homOfLE e) x hx _

variable {R : Type u} [CommRing R]

lemma corr_arithmetic (r : R) : Corr (Sp.raw r) (Sp.global r) :=
  fun _ _ => (Sp.raw_eq_germ _ _).symm

open MvPolynomial

/-- Scalar homomorphism on sections. -/
def scalar (f : X ⟶ Sp R) (U : X.Opens) : R →+* Γ(X, U) :=
  (f.appLE ⊤ U (fun _ _ => trivial)).hom.comp Sp.global.toRingHom

lemma corr_scalar (f : X ⟶ Sp R) (U : X.Opens) (r : R) :
    Corr (f.spCoord r) (scalar f U r) :=
  (corr_arithmetic r).map f U (fun _ _ => trivial)

lemma corr_poly {ι : Type*} {z : ι → X.Raw} {a : ι → Γ(X, U)}
    (f : X ⟶ Sp R) (h : ∀ i, Corr (z i) (a i)) (p : MvPolynomial ι R) :
    Corr (eval₂ f.spCoord z p) (eval₂ (scalar f U) a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C, eval₂_C]; exact corr_scalar f U r
  | add p q ih ih' =>
    intro x hx
    rw [eval₂_add, eval₂_add, map_add, ih x hx, ih' x hx]
    rfl
  | mul_X p i ih =>
    intro x hx
    rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X, map_mul, ih x hx, h i x hx]
    rfl

lemma corr_gen {ι : Type*} {z : ι → X.Raw} {a : ι → Γ(X, U)}
    (f : X ⟶ Sp R) (h : ∀ i, Corr (z i) (a i)) :
    AChart.Gen f z U ↔ Function.Surjective (eval₂ (scalar f U) a) := by
  constructor
  · intro gen t
    obtain ⟨p, hp⟩ := gen _ (of_section t).reg
    exact ⟨p, X.germOs_ext fun x hx =>
      (corr_poly f h p x hx).trans ((hp x hx).trans (X.rawOf_apply _ hx))⟩
  · intro gen s hs
    obtain ⟨t, ht⟩ := hs.exists_section
    obtain ⟨p, rfl⟩ := gen t
    exact ⟨p, fun x hx => (corr_poly f h p x hx).symm.trans (ht x hx)⟩

end OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
