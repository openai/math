module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorReduction
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Spreading a cube

* Points on a scheme over the rings of a Box, forming a cocone under
  the Spec-cube of those rings.
* Spreading to integral points at all but finitely many primes
  (on a model of finite type).
* Passing to points indexed by the cube of finite-level reductions.

We frequently work over bases which are quotients of localizations of ℤ;
for them it is automatic to be a point **over the base**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry Filter

/-- Quotient of localization of ℤ, via a denominator property. -/
class QLZ (A : Type) [CommRing A] : Prop where
  denom (x : A) : ∃ m n : ℤ, IsUnit (n : A) ∧ n * x = m

namespace QLZ

variable {A R : Type} [CommRing A] [CommRing R]

lemma ofLoc (S : Submonoid ℤ) [Algebra ℤ A] [IsLocalization S A] : QLZ A where
  denom x := by
    obtain ⟨⟨m,n⟩,e⟩ := IsLocalization.surj S x
    exact ⟨m,n, by simpa using IsLocalization.map_units A n,
      by simpa [mul_comm] using e⟩

instance : QLZ ℚ := ofLoc (nonZeroDivisors ℤ)

instance (S : Submonoid ℤ) : QLZ (Localization S) := ofLoc S

lemma ofInt (h : Function.Surjective (Int.cast : ℤ → A)) : QLZ A where
  denom x := by obtain ⟨m,rfl⟩ := h x; exact ⟨m,1, by simp, by simp⟩

instance (n : ℕ) : QLZ (ZMod n) := ofInt ZMod.intCast_surjective

variable [QLZ A]

lemma ring_ext (f g : A →+* R) : f = g := by
  ext x
  obtain ⟨m,n,h,e⟩ := denom x
  apply (h.map f).mul_right_inj.mp
  rw [← map_mul, e, show f (n : A) = g n by simp, ← map_mul, e]
  simp

lemma sp_ext (f g : Sp R ⟶ Sp A) : f = g := by
  rw [← Sp.map_pre f, ring_ext (Sp.pre f) (Sp.pre g), Sp.map_pre]

lemma map_inj (X : SchFT A) {S : Type} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) :
    Function.Injective (fun x : X.X.pt R => x.map f) := by
  have : IsSchemeTheoreticallyDominant (Sp.map f) := dense_specMap _ hf
  intro x y h
  exact Scheme.pt.ext (ext_of_dense X.π (sp_ext ..) (Sp.map f) (congrArg Scheme.pt.hom h))

end QLZ

section
open Spread

lemma exists_fg_lift {S : Scheme.{0}} [LocallyOfFinitePresentation (Limits.terminal.from S)]
    {R : Type} [CommRing R] (x : S.pt R) :
    ∃ I : Finset R, ∃ y : S.pt (Algebra.adjoin ℤ (I : Set R)),
      y.map (Algebra.adjoin ℤ (I : Set R)).val.toRingHom = x := by
  classical
  have h := (RingTower.fg ℤ R).spec.descends_map
    (WithTop.coe_ne_top (a := (∅ : Finset R))) (Limits.terminal.from S)
    (Limits.terminal.from _) x.hom (Limits.terminal.hom_ext ..)
  obtain ⟨I,_,g,e,-⟩ := (tendsto_coe_stages.eventually h).exists
  exact ⟨I,⟨g⟩,Scheme.pt.ext e⟩

set_option backward.isDefEq.respectTransparency false in
lemma eventually_lift {S : Scheme.{0}} [LocallyOfFinitePresentation (Limits.terminal.from S)]
    {R : Type} [CommRing R] {P : Type} {l : Filter P}
    (O : P → Subring R) (h : ∀ r : R, ∀ᶠ p in l, r ∈ O p) (x : S.pt R) :
    ∀ᶠ p in l, ∃ y : S.pt (O p), y.map (O p).subtype = x := by
  obtain ⟨I,x,rfl⟩ := exists_fg_lift x
  have : ∀ᶠ p in l, ∀ r ∈ I, r ∈ O p :=
    (eventually_all_finset I).mpr fun r _ => h r
  filter_upwards [this] with p hp
  have h' : Algebra.adjoin ℤ (I : Set R) ≤ subalgebraOfSubring (O p) :=
    Algebra.adjoin_le fun r hr => hp r hr
  refine ⟨x.map (Subalgebra.inclusion h').toRingHom, ?_⟩
  rw [Scheme.pt.map_map]
  rfl

end

variable {n : ℕ}

def fromFull (a : Vertex n) : Vertex.full n ⟶ a :=
  ⟨∅, Finset.empty_subset _, Finset.empty_subset _⟩

namespace Box

variable (B : Box n) {S : Scheme.{0}}

/-- The parallel faces agree on a point, so it induces
a whole compatible cube. -/
def Faces (x : S.pt (B.R (Vertex.full n))) : Prop :=
  ∀ {a} (f g : Vertex.full n ⟶ a), x.map (B.face f) = x.map (B.face g)

variable {B} in
lemma Faces.pt {x : S.pt (B.R (Vertex.full n))} (h : B.Faces x)
    {T : Scheme.{0}} (k : S ⟶ T) :
    B.Faces (k.pt x) := by
  intro a f g
  rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map, h f g]

structure OPoints (p : Nat.Primes) (S : Scheme.{0}) where
  pt (a) : S.pt (B.O p a)
  face {a b} (f : a ⟶ b) : (pt a).map (B.Oface p f) = pt b

lemma spread {A : Type} [CommRing A] [QLZ A] (X : SchFT A)
    [LocallyOfFinitePresentation (Limits.terminal.from X.X)]
    (x : X.X.pt (B.R (Vertex.full n))) (hx : B.Faces x) :
    ∀ᶠ p in cofinite, ∃ y : B.OPoints p X.X,
      (y.pt (Vertex.full n)).map (B.O p _).subtype = x := by
  let r (a) := x.map (B.face (fromFull a))
  have h (a) : ∀ᶠ p in cofinite, ∃ y : X.X.pt (B.O p a), y.map (B.O p a).subtype = r a :=
    eventually_lift (fun p => B.O p a) B.integral (r a)
  filter_upwards [eventually_all.mpr h] with p hp
  choose y hy using hp
  have face {a b} (f : a ⟶ b) : (y a).map (B.Oface p f) = y b := by
    apply QLZ.map_inj X (B.O p b).subtype Subtype.val_injective
    dsimp only
    rw [Scheme.pt.map_map]
    change (y a).map ((B.face f).comp (B.O p a).subtype) = _
    rw [← Scheme.pt.map_map, hy, hy]
    unfold r
    have e : B.face (fromFull a ≫ f) = (B.face f).comp (B.face (fromFull a)) :=
      RingHom.ext (B.face_comp _ _)
    rw [Scheme.pt.map_map, ← e]
    exact hx _ _
  refine ⟨⟨y, face⟩, (hy _).trans ?_⟩
  unfold r
  rw [hx _ (𝟙 _), show B.face (𝟙 _) = RingHom.id _ from RingHom.ext B.face_id,
    Scheme.pt.map_id]

variable (p : Nat.Primes) (s : ℕ)

def modToQ (a : Vertex n) : ZMod (p.val^s) →+* B.Q p s a :=
  ZMod.castHom (ringChar.dvd (B.Q_rel ..)) _

structure QPoints (S : Scheme.{0}) where
  pt (a) : S.pt (B.Q p s a)
  face {a b} (f : a ⟶ b) : (pt a).map (B.Qface p s f) = pt b

variable {B p s}

/-- Precompose cube with Frobenius lift. -/
def QPoints.step (q : B.QPoints p s S) : B.QPoints p s S where
  pt a := (q.pt a).map (B.Qphi p s)
  face {a b} f := by
    rw [← q.face f, Scheme.pt.map_map, Scheme.pt.map_map]
    exact congrArg _ (RingHom.ext (fun x => (B.Qphi_face p s f x).symm))

lemma QPoints.steps_pt (q : B.QPoints p s S) (k : ℕ) (a) :
    (step^[k] q).pt a = (q.pt a).map (B.Qphi p s ^ k) := by
  induction k with
  | zero => exact (Scheme.pt.map_id _).symm
  | succ k h =>
    rw [Function.iterate_succ_apply', step]
    dsimp only
    rw [h, Scheme.pt.map_map, pow_succ']
    rfl

/-- Reduce and pass to a model over a residue-level base. -/
lemma OPoints.reduce
    {R A : Type} [CommRing R] [CommRing A] [QLZ R] [QLZ A]
    {u : Sp A ⟶ Sp R} {Y : SchFT R} {Z : SchFT A}
    (y : B.OPoints p Y.X) (c : SFT.Cart u Z Y) (h : A →+* ZMod (p.val^s)) :
    ∃ z : B.QPoints p s Z.X, ∀ a, c.hom.pt (z.pt a) = (y.pt a).map (B.red p s) := by
  have e (a) : ∃ z : Z.X.pt (B.Q p s a), c.hom.pt z = (y.pt a).map (B.red p s) :=
    ⟨⟨c.pb.lift _ (Sp.map ((B.modToQ p s a).comp h)) (QLZ.sp_ext ..)⟩,
      Scheme.pt.ext (c.pb.lift_fst ..)⟩
  choose z hz using e
  have face {a b} (f : a ⟶ b) : (z a).map (B.Qface p s f) = z b := by
    have h : c.hom.pt ((z a).map (B.Qface p s f)) = c.hom.pt (z b) := by
      rw [Scheme.pt.pt_map, hz, hz, ← y.face f, Scheme.pt.map_map, Scheme.pt.map_map]
      rfl
    exact Scheme.pt.ext (c.pb.hom_ext (congrArg Scheme.pt.hom h) (QLZ.sp_ext ..))
  exact ⟨⟨z, face⟩, hz⟩

end Box

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
