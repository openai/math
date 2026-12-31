module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace
public import OAI.NumberTheory.Langlands.IsBCExact
public import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.QuotientPoint.Kernel

/-!
# Two modifications: the models

Fix coordinates over the finite field. Plane is indexed by codimension.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two

open AG Space

/-- q is a positive power of the positive characteristic of k. -/
class Power (k : Type) [Field k] (q : ℕ) : Prop where
  prop : ∃ p e : ℕ, p.Prime ∧ CharP k p ∧ 0 < e ∧ q = p ^ e

variable {k : Type} [Field k] {q n i j : ℕ} [Power k q]
  {A B C : CommAlgCat.{0} k}

lemma Power.one_lt (k : Type) [Field k] (q) [Power k q] : 1 < q := by
  obtain ⟨p, e, hp, _, he, rfl⟩ := Power.prop (k := k) (q := q)
  exact one_lt_pow₀ hp.one_lt he.ne'

def power (q) [Power k q] (A : CommAlgCat.{0} k) : A →+* A where
  toFun x := x ^ q
  map_one' := one_pow _
  map_mul' := fun _ _ => mul_pow ..
  map_zero' := zero_pow (Nat.ne_zero_of_lt (Power.one_lt k q))
  map_add' x y := by
    obtain ⟨p, e, hp, _, _, rfl⟩ := Power.prop (k := k) (q := q)
    cases subsingleton_or_nontrivial A

    · exact Subsingleton.elim ..
    · have : Fact p.Prime := ⟨hp⟩
      have := ZeroCast.charP A p
      exact add_pow_char_pow _ _ _ _

abbrev Plan (n i : ℕ) (A : CommAlgCat.{0} k) :=
  QuotientPoint A (Fin n → A) i

def ρ (n : ℕ) (f : A →+* B) : (Fin n → A) →ₛₗ[f] (Fin n → B) :=
  piMapSL fun _ => f.toSemilinearMap

lemma ρ_bc (n) (f : A →+* B) : IsBC (ρ n f) :=
  IsBC.piMap (fun _ => IsBC.ringHom f)

def send (f : A →+* B) : Plan n i A → Plan n i B :=
  QuotientPoint.map (ρ_bc _ f)

lemma send_id (U : Plan n i A) : send (.id _) U = U :=
  U.map_id

lemma send_comp (g : B →+* C) (f : A →+* B) (U : Plan n i A) :
    send (g.comp f) U = send g (send f U) :=
  have : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  U.map_comp (ρ_bc _ g) (ρ_bc _ f)

lemma send_mono (f : A →+* B) {U : Plan n i A} {V : Plan n j A}
    (h : U.kernel ≤ V.kernel) :
    (send f U).kernel ≤ (send f V).kernel :=
  spanMap_mono h

def Plane (k : Type) [Field k] (n i : ℕ) : Space k where
  obj := Plan n i
  map φ := send φ.hom
  map_id := send_id
  map_comp _ _ := send_comp _ _

abbrev H (k : Type) [Field k] (n : ℕ) : QC (pt k) :=
  QC.qsum fun _ : Fin n => QC.unit _

def isoGrass : Plane k n i ≅ Grass (H k n) i where
  hom := ⟨fun x => ⟨(), x⟩, fun _ _ => rfl⟩
  inv := ⟨(·.pt), fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

set_option backward.isDefEq.respectTransparency.types false in
def F (q) [Power k q] : Plane k n i ⟶ Plane k n i where
  app {A} := send (power q A)
  naturality {A B} φ U := by
    have e : (power q B).comp (φ.hom : A →+* B) =
        (φ.hom : A →+* B).comp (power q A) :=
      RingHom.ext fun x => (map_pow φ.hom x q).symm
    change send _ (send _ U) = send _ (send _ U)
    rw [← send_comp, ← send_comp, e]

variable (k q n i)

def minus : Subsp (Plane k n i ×ₛ Plane k n (i+1)) where
  mem x := x.2.kernel ≤ x.1.kernel ∧ x.2.kernel ≤ ((F q).app x.1).kernel
  map {_ _} φ {x} h := by
    constructor
    · exact (send_mono φ.hom.toRingHom h.1 : _)
    · change _ ≤ ((F q).app ((Plane k n i).map φ x.1)).kernel
      rw [(F q).naturality]
      exact (send_mono φ.hom.toRingHom h.2 : _)


def plus : Subsp (Plane k n i ×ₛ Plane k n (i-1)) where
  mem x := x.1.kernel ≤ x.2.kernel ∧ ((F q).app x.1).kernel ≤ x.2.kernel
  map {_ _} φ {x} h := by
    constructor
    · exact (send_mono φ.hom.toRingHom h.1 : _)
    · change ((F q).app ((Plane k n i).map φ x.1)).kernel ≤ _
      rw [(F q).naturality]
      exact (send_mono φ.hom.toRingHom h.2 : _)

abbrev Minus := (minus k q n i).space

/-- Used for i > 0. -/
abbrev Plus := (plus k q n i).space

variable {k q n i}

def um : Minus k q n i ⟶ Plane k n i :=
  (minus k q n i).ι ≫ prod.fst

def v : Minus k q n i ⟶ Plane k n (i+1) :=
  (minus k q n i).ι ≫ prod.snd

def up : Plus k q n i ⟶ Plane k n i :=
  (plus k q n i).ι ≫ prod.fst

def s : Plus k q n i ⟶ Plane k n (i-1) :=
  (plus k q n i).ι ≫ prod.snd

def rotate : Minus k q n i ⟶ Plus k q n (i+1) :=
  (plus k q n (i+1)).lift (prod.lift v (um ≫ F q)) (fun {A} x =>
    ⟨x.2.2, (send_mono (power q A) x.2.1 : _)⟩)

variable (k q n i)

/-- Subspaces fixed by Frobenius. -/
abbrev Rational := {U : Plane k n i (CommAlgCat.of k k) // (F q).app U = U}

def N : ℕ := Nat.card (Rational k q n i)

end OAI.NumberTheory.Langlands.LatticeModifications.Two


end
end

/-!
# Bands

Algebra of intervals between two subspaces.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {n q i j l : ℕ}

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

abbrev Band (U V : Submodule R M) := V ⧸ U.comap V.subtype

namespace Band

def mk (U V : Submodule R M) : V →ₗ[R] Band U V :=
  Submodule.mkQ _

variable {U V W P : Submodule R M}

lemma surj_mk : Surjective (mk U V) := Submodule.mkQ_surjective _

@[simp] lemma mk_eq (x) : mk U V x = 0 ↔ x.val ∈ U :=
  Submodule.Quotient.mk_eq_zero _

lemma exact (h : U ≤ V) : Exact (Submodule.inclusion h) (mk U V) := by
  intro x
  rw [mk_eq]
  exact ⟨fun p => ⟨⟨_,p⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩

/-- Inclusion in the quotient by the smaller. -/
def incl (U V : Submodule R M) : Band U V →ₗ[R] (M ⧸ U) :=
  Submodule.mapQ _ _ V.subtype le_rfl

lemma incl_mk (x) : incl U V (mk U V x) = U.mkQ x.val := rfl


lemma inj_incl : Injective (incl U V) := by
  rw [injective_iff_map_eq_zero]
  intro x; obtain ⟨x,rfl⟩ := surj_mk x
  rw [incl_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mk_eq]
  exact id

lemma exact_factor (h : U ≤ V) : Exact (incl U V) (Submodule.factor h) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    change V.mkQ x = 0 → _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact fun hx => ⟨mk _ _ ⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := surj_mk x
    exact (Submodule.Quotient.mk_eq_zero V).mpr x.property

lemma rank {i j : ℕ} (hu : HasRank R (M ⧸ U) i) (hv : HasRank R (M ⧸ V) j)
    (h : U ≤ V) : HasRank R (Band U V) (i-j) :=
  hu.of_exact_left hv (exact_factor h) inj_incl (Submodule.factor_surjective _)

lemma add_rank {i j : ℕ} (hu : HasRank R (Band U V) i) (hv : HasRank R (M ⧸ V) j)
    (h : U ≤ V) : HasRank R (M ⧸ U) (i+j) :=
  hu.of_exact hv (exact_factor h) inj_incl (Submodule.factor_surjective _)

section
variable {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S}
    {U' V' : Submodule S N}
    (f : M →ₛₗ[σ] N)

def map (l : U ≤ U'.comap f) (r : V ≤ V'.comap f) :
    Band U V →ₛₗ[σ] Band U' V' :=
  Submodule.mapQ _ _ (f.restrict (fun _ x => r x)) (fun _ x => l x)

@[simp] lemma map_mk (l : U ≤ U'.comap f) (r : V ≤ V'.comap f) (x) :
    map f l r (mk _ _ x) = mk _ _ ⟨f x.val,r x.property⟩ := rfl

end

def shift (l : U ≤ V) (r : W ≤ P) : Band U W →ₗ[R] Band V P :=
  map LinearMap.id l r

@[simp] lemma shift_mk (l : U ≤ V) (r : W ≤ P) (x) :
    shift l r (mk _ _ x) = mk _ _ ⟨x.val,r x.property⟩ := rfl

lemma shift_zero (l : U ≤ V) (r : W ≤ P) :
    shift l r = 0 ↔ W ≤ V := by
  constructor
  · intro h x hx
    have : shift l r (mk _ _ ⟨x,hx⟩) = 0 := by rw [h]; rfl
    rwa [shift_mk,mk_eq] at this
  · intro h
    apply LinearMap.ext
    intro x; obtain ⟨x,rfl⟩ := surj_mk x
    rw [LinearMap.zero_apply,shift_mk,mk_eq]
    exact h x.property

lemma shift_inj (U) (h : W ≤ P) :
    Injective (shift (le_refl U) h) := by
  rw [injective_iff_map_eq_zero]
  intro x; obtain ⟨x,rfl⟩ := surj_mk x
  rw [shift_mk,mk_eq,mk_eq]
  exact id

lemma shift_surj (h : U ≤ V) (W) :
    Surjective (shift h (le_refl W)) := by
  intro x; obtain ⟨x,rfl⟩ := surj_mk x
  exact ⟨mk _ _ x,rfl⟩

lemma shift_exact (l : U ≤ V) (r : V ≤ W) :
    Exact (shift le_rfl r) (shift l le_rfl) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := surj_mk x
    rw [shift_mk,mk_eq]
    exact fun hx => ⟨mk _ _ ⟨_,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := surj_mk x
    rw [shift_mk,shift_mk,mk_eq]
    exact x.property

/-- All submodules in a band come uniquely from an intermediate submodule. -/
lemma middle (h : U ≤ W) (K : Submodule R (Band U W)) :
    ∃ V, ∃ l : U ≤ V, V ≤ W ∧ LinearMap.ker (shift l (le_refl W)) = K := by
  let V := (K.comap (mk U W)).map W.subtype
  have hv (x : W) : x.val ∈ V ↔ mk U W x ∈ K :=
    ⟨by
      rintro ⟨y,hy,e⟩
      obtain rfl : y = x := Subtype.ext e
      exact hy, fun h => ⟨x,h,rfl⟩⟩
  refine ⟨V,fun x hx => (hv ⟨x,h hx⟩).mpr (by rw [(mk_eq _).mpr hx]; exact K.zero_mem),
    ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · ext x
    obtain ⟨x,rfl⟩ := surj_mk x
    rw [LinearMap.mem_ker,shift_mk,mk_eq]
    exact hv _

lemma middle_unique (l : U ≤ V) (l' : U ≤ P) (r : V ≤ W) (r' : P ≤ W)
    (he : LinearMap.ker (shift l (le_refl W)) = LinearMap.ker (shift l' (le_refl W))) :
    V = P := by
  have e (x : M) (hx : x ∈ W) : x ∈ V ↔ x ∈ P := by
    simpa only [LinearMap.mem_ker,shift_mk,mk_eq] using
      (SetLike.ext_iff.mp he (mk _ _ ⟨x,hx⟩))
  exact le_antisymm (fun x hx => (e x (r hx)).mp hx) (fun x hx => (e x (r' hx)).mpr hx)

end Band
end

section
variable {U : Plan n i A} {U' : Plan n i B}
    {V : Plan n j A} {V' : Plan n j B} {f : A →+* B}

lemma map_le (h : send f U = U') : U.kernel ≤ U'.kernel.comap (ρ n f) := by
  subst U'
  exact le_comap_spanMap

def widen (l : send f U = U') (r : send f V = V') :
    Band U.kernel V.kernel →ₛₗ[f] Band U'.kernel V'.kernel :=
  Band.map _ (map_le l) (map_le r)

lemma widen_bc (h : U.kernel ≤ V.kernel) (l : send f U = U') (r : send f V = V') :
    IsBC (widen l r) := by
  subst U' V'
  exact (U.isBC_kernel (ρ_bc n f)).of_right_exact (V.isBC_kernel (ρ_bc n f))
    (Band.exact h) Band.surj_mk
    (Band.exact (send_mono f h)) Band.surj_mk (fun _ => rfl) (fun _ => rfl)

end

variable {X Y : Space k}

def Below (a : X ⟶ Plane k n i) (b : X ⟶ Plane k n j) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ (x : X A), (a.app x).kernel ≤ (b.app x).kernel

lemma send_app (a : X ⟶ Plane k n i) {x : X A} {y : X B} {φ : A ⟶ B}
    (h : X.map φ x = y) : send φ.hom.toRingHom (a.app x) = (a.app y) := by
  rw [← h,a.naturality]
  rfl


namespace Below
variable {a : X ⟶ Plane k n i} {b : X ⟶ Plane k n j} {c : X ⟶ Plane k n l}

lemma refl (a : X ⟶ Plane k n i) : Below a a := fun _ _ => le_rfl

lemma trans (h : Below a b) (g : Below b c) : Below a c :=
  fun _ x => (h x).trans (g x)

lemma pre (h : Below a b) (f : Y ⟶ X) : Below (f ≫ a) (f ≫ b) :=
  fun _ x => h (f.app x)

/-- Band bundle. Pullback along any map is defeq the band bundle on
the pullback incidence. -/
def piece (h : Below a b) : QC X :=
  QC.mk' (fun x => ModuleCat.of _ (Band (a.app x).kernel (b.app x).kernel))
    (fun _ p => widen (send_app a p) (send_app b p))
    (fun _ x => by obtain ⟨x,rfl⟩ := Band.surj_mk x; rfl)
    (fun _ _ _ _ x => by obtain ⟨x,rfl⟩ := Band.surj_mk x; rfl)
    (fun _ _ => widen_bc (h _) _ _)

lemma rank (h : Below a b) : h.piece.HasRank (i-j) :=
  fun _ x => Band.rank (a.app x).hasRank (b.app x).hasRank (h x)

def shift (h : Below a b) {p : ℕ} {d : X ⟶ Plane k n p} (g : Below c d)
    (u : Below a c) (v : Below b d) :
    h.piece ⟶ g.piece :=
  QC.Hom.mk' (fun x => Band.shift (u x) (v x)) (fun _ _ x => by
    obtain ⟨x,rfl⟩ := Band.surj_mk x
    rfl)

end Below

end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-! # The four quotient lines -/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {n q i j l : ℕ}
    [Power k q] {X : Space k}

def Below.line {a : X ⟶ Plane k n (i+1)} {b : X ⟶ Plane k n i}
    (h : Below a b) : QC.Line X :=
  ⟨h.piece, by simpa using h.rank⟩

lemma inU : Below (v (k := k) (q := q) (n := n) (i := i)) um :=
  fun _ x => x.2.1

lemma inF : Below (v (k := k) (q := q) (n := n) (i := i)) (um ≫ F q) :=
  fun _ x => x.2.2

lemma hasU : Below (up (k := k) (q := q) (n := n) (i := i)) s :=
  fun _ x => x.2.1

lemma hasF : Below (up (k := k) (n := n) (q := q) (i := i) ≫ F q) s :=
  fun _ x => x.2.2

inductive Letter where
  | A | B

/-- Quotient lines A₋ and B₋. -/
def left : Letter → QC.Line (Minus k q n i)
  | .A => inU.line
  | .B => inF.line

/-- Quotient lines A₊ and B₊. -/
def right : Letter → QC.Line (Plus k q n (i+1))
  | .A => hasF.line
  | .B => hasU.line

def Am : Pic (Minus k q n i) := (left .A).cls
def Bm : Pic (Minus k q n i) := (left .B).cls
def Ap : Pic (Plus k q n (i+1)) := (right .A).cls
def Bp : Pic (Plus k q n (i+1)) := (right .B).cls

end OAI.NumberTheory.Langlands.LatticeModifications.Two
