module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Enhancement
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Benign frames

Algebraic or with a rank-one valuation base (discreteness not required),
and control of the coefficients. Sets up the statements of the affine
algebra results (`Exactness`): flatness, separation, compatibility with
finite morphisms, and (in `Stability`) stability under suitable base changes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Function

universe u

/-- Commutative-ring pushout using explicit ring homomorphisms.
Top `t`, left `l`, right `r`, bottom `b`.
-/
abbrev RingPushout {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (t : A →+* B) (l : A →+* C) (r : B →+* D) (b : C →+* D) : Prop :=
  CategoryTheory.IsPushout (CommRingCat.ofHom t) (CommRingCat.ofHom l)
    (CommRingCat.ofHom r) (CommRingCat.ofHom b)

lemma RingPushout.eq {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {t : A →+* B} {l : A →+* C} {r : B →+* D} {b : C →+* D} (h : RingPushout t l r b) :
    r.comp t = b.comp l :=
  congrArg CommRingCat.Hom.hom h.w

/-- Rank-one valuation domain with `p` nonzero of strictly positive value. -/
structure RankOne (O : Type) [CommRing O] (p : ℕ) : Prop where
  domain : IsDomain O
  valuation : PreValuationRing O
  nz : (p:O) ≠ 0
  nonunit : ¬ IsUnit (p:O)
  exists_dvd_pow {x y : O} : x ≠ 0 → ¬ IsUnit y → ∃ n : ℕ, x ∣ y ^ n

namespace Frame

variable {O O' O'' K K' K'' A B C : Type}
  [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K'']
  [CommRing A] [CommRing B] [CommRing C]
  (F : Frame O K) {G : Frame O' K'} {H : Frame O'' K''}
  {σ : O →+* O'} {μ : K →+* K'} {σ' : O' →+* O''} {μ' : K' →+* K''}

/-- Either algebraic (`p = 0`) or rank-one valuation ring and suitable coefficients. -/
def Benign : Prop :=
  F.p = 0 ∨ (RankOne O F.p ∧ (¬ F.full → F.coeff.subtype.IsIntegral))

lemma benign_alg : F.alg.Benign := Or.inl rfl

lemma Benign.completed {F : Frame O K} (h : F.Benign) : F.completed.Benign :=
  h.imp id fun a => ⟨a.1, fun hn => (hn trivial).elim⟩

lemma Benign.unloc {F : Frame O K} (h : F.Benign) : F.unloc.Benign := h

/-- No extra coefficients needed for completion of the base. -/
def Sealed : Prop := WeaklyComplete F.p (F.S (.id O))

lemma sealed_alg : F.alg.Sealed := weaklyComplete_zero _

variable {F}

lemma Sealed.unloc (h : F.Sealed) : F.unloc.Sealed := h

lemma Sealed.scalars_bijective (h : F.Sealed) :
    Bijective (F.scalars (.id O)) := F.scalars_bijective h

lemma sealed_of_complete (h : IsAdicComplete (powerIdeal F.p O) O) : F.Sealed :=
  WeaklyComplete.of_adicComplete ..

namespace Compatible

variable (c : F.Compatible G σ μ)

def onCoeff (h : ¬ G.full) : F.coeff →+* G.coeff :=
  σ.restrict _ _ fun _ ha => c.coeff h ⟨_,ha,rfl⟩

/-- Same mode of completion; only a finite change of coefficients. -/
structure Tight : Prop where
  p_eq : F.p = G.p
  full : G.full → F.full
  finite (h : ¬ G.full) : (c.onCoeff h).Finite

lemma tight_completed (hp : F.p = G.p) : c.completed.Tight :=
  ⟨hp, _root_.id, fun hn => (hn trivial).elim⟩

variable {c}

lemma Tight.unloc (h : c.Tight) : c.unloc.Tight :=
  ⟨h.p_eq,h.full,h.finite⟩

lemma tight_id : (Compatible.id F).Tight :=
  ⟨rfl,_root_.id,fun _ => RingHom.Finite.id _⟩

lemma tight_ofUnloc : F.ofUnloc.Tight :=
  ⟨rfl,_root_.id,fun _ => RingHom.Finite.id _⟩

/-- Base-change property of enhancements. -/
def Stable (c : F.Compatible G σ μ) : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] {τ : O →+* A} {ν : O' →+* B} {f : A →+* B},
    τ.FiniteType → ∀ h : RingPushout τ σ f ν,
      RingPushout (F.scalars τ) μ (c.map f h.eq) (G.scalars ν)

end Compatible

variable (F)

open scoped TensorProduct

/-- Affine algebra results for one frame and algebra. -/
structure ExactAt (τ : O →+* A) : Prop where
  /-- Bounded p-torsion in any finite A-module. -/
  torsion (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ c : ℕ, ∀ (m : M) (n : ℕ), F.p ^ n • m = 0 → F.p ^ c • m = 0
  /-- Flatness. -/
  flatW : (F.toW τ).Flat
  flat : (F.unit τ).Flat
  /-- Separation for extended finite modules over W. -/
  hausdorff (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsHausdorff (powerIdeal F.p (F.W τ)) (F.W τ ⊗[A] M)
  /-- Compatibility with finite morphisms. Includes quotients by arbitrary ideals. -/
  finiteW {B : Type} [CommRing B] (f : A →+* B) {ν : O →+* B} (e : f.comp τ = ν) :
    f.Finite → RingPushout f (F.toW τ) (F.toW ν) (F.mapW f e)
  finite {B : Type} [CommRing B] (f : A →+* B) {ν : O →+* B} (e : f.comp τ = ν) :
    f.Finite → RingPushout f (F.unit τ) (F.unit ν) (F.map f e)

end Frame

/-- Exactness results for enhancements of finite type algebras in all benign frames. -/
def Exactness : Prop :=
  ∀ {O K A : Type} [CommRing O] [CommRing K] [CommRing A]
    {F : Frame O K} {τ : O →+* A}, F.Benign → τ.FiniteType → F.ExactAt τ

/-- Stability under changes of base. The last clause covers e.g.
passing to an algebraic closure when working with weak completion
with controlled coefficients (`Tight` ensures this control is preserved). -/
structure Stability : Prop where
  zero {O O' K K' : Type} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
      {F : Frame O K} {G : Frame O' K'} {σ μ} (c : F.Compatible G σ μ) :
    F.p = 0 → G.p = 0 → c.Stable
  finite {O O' K K' : Type} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
      {F : Frame O K} {G : Frame O' K'} {σ μ} (c : F.Compatible G σ μ) :
    F.Benign → c.Tight → σ.Finite → c.Stable
  large {O O' K K' : Type} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
      {F : Frame O K} {G : Frame O' K'} {σ μ} (c : F.Compatible G σ μ) :
    F.Benign → G.Benign → c.Tight → ¬ F.full → F.Sealed → Injective σ → c.Stable

namespace Stability
variable {O K : Type} [CommRing O] [CommRing K]

lemma ofUnloc (s : Stability) {F : Frame O K} (h : F.Benign) :
    F.ofUnloc.Stable :=
  s.finite _ h.unloc Frame.Compatible.tight_ofUnloc (RingHom.Finite.id _)

end Stability

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
