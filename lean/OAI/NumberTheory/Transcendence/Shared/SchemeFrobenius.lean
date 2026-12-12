module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.Algebra.CharP.Frobenius

/-! # Absolute Frobenius of a scheme of characteristic p

Base map definitionally the identity; on sections and stalks is p-th power.
Hypothesis is that p is zero as a global section, works too on empty schemes.
Also packaged on `SchFT (ZMod p)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- Ring power map using vanishing rather than CharP. -/
def powMapChar (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    (n : ℕ) : R →+* R where
  toFun x := x ^ p ^ n
  map_one' := one_pow _
  map_mul' x y := mul_pow _ _ _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  map_add' x y := by
    nontriviality R
    have := (CharP.charP_iff_prime_eq_zero (R := R) Fact.out).mpr h
    exact add_pow_char_pow _ _ _ _

theorem powMapChar_apply {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : (p : R) = 0) (n : ℕ) (r : R) : powMapChar R p h n r = r ^ p ^ n := rfl

variable (X : Scheme.{u})

theorem natCast_zero_app {p : ℕ} (h : (p : Γ(X, ⊤)) = 0) (U : X.Opens) :
    (p : Γ(X, U)) = 0 := by
  rw [← map_natCast (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom, h, map_zero]

variable (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

def iterateFrobeniusPsh (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app U := CommRingCat.ofHom (powMapChar _ p (X.natCast_zero_app h U.unop) n)
    naturality U V i := by
      ext s
      exact (map_pow (X.presheaf.map i).hom s (p ^ n)).symm
  }

lemma iterateFrobeniusPsh_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobeniusPsh p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) := by
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  exact (PresheafedSpace.stalkMap_germ_apply (X.iterateFrobeniusPsh p h n) U x hU s).trans
    (map_pow (X.presheaf.germ U x hU).hom s _)

/-- Absolute Frobenius, `n` times iterated. -/
def iterateFrobenius (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) : X ⟶ X :=
  ⟨⟨X.iterateFrobeniusPsh p h n, by
    intro x
    constructor
    intro a ha
    rw [show ((X.iterateFrobeniusPsh p h n).stalkMap x).hom a = _
      from X.iterateFrobeniusPsh_stalkMap p h n x a] at ha
    exact (isUnit_pow_iff (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)).mp ha⟩⟩

@[simp] lemma iterateFrobenius_apply (x : X) :
    X.iterateFrobenius p h n x = x := rfl

lemma iterateFrobenius_app (U : X.Opens) (a : Γ(X, U)) :
    (X.iterateFrobenius p h n).app U a = (a ^ p ^ n : Γ(X, U)) := rfl

lemma iterateFrobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobenius p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) :=
  X.iterateFrobeniusPsh_stalkMap p h n x a

lemma iterateFrobenius_add (m n : ℕ) :
    X.iterateFrobenius p h (m + n) =
      X.iterateFrobenius p h m ≫ X.iterateFrobenius p h n := by
  refine Hom.ext rfl ?_
  intro U
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  change s ^ p ^ (m+n) = (s ^ p ^ n) ^ p ^ m
  rw [pow_add, mul_comm, pow_mul]

@[simp] lemma iterateFrobenius_zero : X.iterateFrobenius p h 0 = 𝟙 X := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  change s ^ p ^ 0 = s
  rw [pow_zero, pow_one]

@[reassoc] lemma iterateFrobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ)
    (f : X ⟶ Y) :
    f ≫ Y.iterateFrobenius p hY n = X.iterateFrobenius p hX n ≫ f := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  exact map_pow (f.app U).hom s _

variable {R : Type u} [CommRing R]

omit [Fact p.Prime] in
lemma natCast_zero_Sp (hR : (p : R) = 0) :
    (p : Γ(Sp R, ⊤)) = 0 := by
  calc
    _ = (ΓSpecIso (.of R)).inv.hom (p : R) := (map_natCast _ _).symm
    _ = 0 := by rw [hR]; exact map_zero _

omit [Fact p.Prime] in
lemma Hom.natCast_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hY : (p : Γ(Y, ⊤)) = 0) : (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom, hY, map_zero]

lemma iterateFrobenius_Sp' (hR : (p : R) = 0) (n : ℕ) :
    (Sp R).iterateFrobenius p (natCast_zero_Sp p hR) n =
      Sp.map (powMapChar R p hR n) := by
  apply ext_of_isAffine
  unfold Sp.map
  rw [← cancel_mono (ΓSpecIso _).hom, ΓSpecIso_naturality]
  ext s
  exact map_pow (ΓSpecIso (.of R)).hom.hom s _

lemma iterateFrobenius_pt' (hR : (p : R) = 0) (x : X.pt R) :
    (X.iterateFrobenius p h n).pt x = x.map (powMapChar R p hR n) := by
  ext
  rw [pt.hom_pt, pt.hom_map, ← iterateFrobenius_Sp']
  exact iterateFrobenius_naturality ..

lemma iterateFrobenius_Sp [CharP R p] :
    (Sp R).iterateFrobenius p (natCast_zero_Sp p (CharP.cast_eq_zero R p)) n =
      Sp.map (_root_.iterateFrobenius R p n) := by
  exact iterateFrobenius_Sp' p (CharP.cast_eq_zero R p) n

lemma iterateFrobenius_pt [CharP R p] (x : X.pt R) :
    (X.iterateFrobenius p h n).pt x = x.map (_root_.iterateFrobenius R p n) := by
  ext
  rw [pt.hom_pt, pt.hom_map, ← iterateFrobenius_Sp]
  exact iterateFrobenius_naturality ..

/-- Absolute Frobenius of a scheme of characteristic p. -/
def frobenius (h : (p : Γ(X, ⊤)) = 0) : X ⟶ X :=
  X.iterateFrobenius p h 1

@[simp] lemma frobenius_apply (x : X) : X.frobenius p h x = x := rfl

lemma frobenius_app (U : X.Opens) (a : Γ(X, U)) :
    (X.frobenius p h).app U a = (a ^ p : Γ(X, U)) := by
  change a ^ p ^ 1 = a ^ p
  rw [pow_one]

lemma frobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.frobenius p h).stalkMap x a = (a ^ p : X.presheaf.stalk x) := by
  have := iterateFrobenius_stalkMap X p h 1 x a
  rw [pow_one] at this
  exact this

@[reassoc] lemma frobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (f : X ⟶ Y) :
    f ≫ Y.frobenius p hY = X.frobenius p hX ≫ f :=
  iterateFrobenius_naturality p hX hY 1 f

lemma frobenius_Sp [CharP R p] :
    (Sp R).frobenius p (natCast_zero_Sp p (CharP.cast_eq_zero R p)) =
      Sp.map (_root_.frobenius R p) := by
  rw [frobenius, iterateFrobenius_Sp, iterateFrobenius_one]

lemma frobenius_pt [CharP R p] (x : X.pt R) :
    (X.frobenius p h).pt x = x.map (_root_.frobenius R p) := by
  rw [frobenius, iterateFrobenius_pt, iterateFrobenius_one]

lemma frobenius_pow :
    End.of (X.frobenius p h) ^ n = X.iterateFrobenius p h n := by
  induction n with
  | zero => rw [iterateFrobenius_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', ih, iterateFrobenius_add _ _ _ _ 1]
    rfl

end Scheme

namespace SFT

lemma natCast_zero {R : Type u} [CommRing R] (X : SchFT R)
    (p : ℕ) (h : (p : R) = 0) : (p : Γ(X.X, ⊤)) = 0 :=
  X.π.natCast_zero p (Scheme.natCast_zero_Sp p h)

variable {p : ℕ} [Fact p.Prime] (X : SchFT (ZMod p))

/-- Absolute Frobenius over the prime field. -/
def frob : X ⟶ X :=
  ⟨X.X.frobenius p (X.natCast_zero p (CharP.cast_eq_zero _ _)), by
    rw [← Scheme.frobenius_naturality p _
      (Scheme.natCast_zero_Sp p (CharP.cast_eq_zero _ _)), Scheme.frobenius_Sp]
    rw [Subsingleton.elim (frobenius (ZMod p) p) (.id _), Sp.map_id, Category.comp_id]⟩

lemma frob_hom :
    X.frob.hom = X.X.frobenius p (X.natCast_zero p (CharP.cast_eq_zero _ _)) := rfl

@[reassoc] lemma frob_naturality {X Y : SchFT (ZMod p)} (f : X ⟶ Y) :
    f ≫ Y.frob = X.frob ≫ f :=
  Hom.ext (Scheme.frobenius_naturality p _ _ f.hom)

end SFT

end AlgebraicGeometry
