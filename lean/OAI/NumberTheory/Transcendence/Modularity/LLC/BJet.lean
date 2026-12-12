module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

universe u
variable {X Y Z : Scheme.{u}}
  {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]

namespace Jt

variable (R)

/-- Truncate modulo m^s. -/
abbrev Quotient (s : ℕ) := R ⧸ maximalIdeal R ^ s

abbrev proj (s : ℕ) : R →+* Quotient R s := Ideal.Quotient.mk _

lemma proj_eq (s : ℕ) (x y : R) :
    proj R s x = proj R s y ↔ x - y ∈ maximalIdeal R ^ s :=
  Ideal.Quotient.eq

variable {R}

/-- Lift on jets. -/
def map (f : R →+* A) [IsLocalHom f] {s t : ℕ} (h : t ≤ s) :
    Quotient R s →+* Quotient A t :=
  Ideal.Quotient.lift _ ((proj A t).comp f) (by
    intro r hr
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    suffices (maximalIdeal R ^ s).map f ≤ maximalIdeal A ^ t from this (Ideal.mem_map_of_mem _ hr)
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono (map_maximalIdeal_le f) _).trans (Ideal.pow_le_pow_right h))

lemma map_proj (f : R →+* A) [IsLocalHom f] {s t : ℕ} (h : t ≤ s) :
    (map f h).comp (proj R s) = (proj A t).comp f := rfl

lemma localRing (R : Type u) [CommRing R] [IsLocalRing R] {s : ℕ} (hs : 0 < s) :
    IsLocalRing (Quotient R s) := by
  have ne : maximalIdeal R ^ s ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self (by omega))
  have : Nontrivial (Quotient R s) := Ideal.Quotient.nontrivial_iff.mpr ne
  exact .of_surjective' (proj R s) Ideal.Quotient.mk_surjective

instance {s : ℕ} [IsLocalRing (Quotient R s)] : IsLocalHom (proj R s) :=
  .of_surjective _ Ideal.Quotient.mk_surjective

/-- Truncate an R-point. -/
def trunc (p : X.pt R) (s : ℕ) : X.pt (Quotient R s) :=
  p.map (proj R s)

lemma map_trunc (p : X.pt R) (f : R →+* A) [IsLocalHom f] {s t : ℕ} (h : t ≤ s) :
    (trunc p s).map (map f h) = trunc (p.map f) t := by
  rw [trunc, trunc, Scheme.pt.map_map, Scheme.pt.map_map, map_proj]

lemma pt_trunc (f : X ⟶ Y) (p : X.pt R) (s : ℕ) :
    f.pt (trunc p s) = trunc (f.pt p) s :=
  Scheme.pt.pt_map ..

lemma support_trunc (p : X.pt R) (s : ℕ) [IsLocalRing (Quotient R s)] :
    (trunc p s).support = p.support :=
  p.support_map _

lemma ptOs_trunc (f : X ⟶ Y) (s : ℕ) (x : X) (y : Y) (e : f x = y) :
    f.pt (trunc (X.ptOs x) s) =
      (Y.ptOs y).map ((proj _ s).comp (f.mapOs' x y e)) := by
  subst y
  rw [pt_trunc, Scheme.pt_ptOs, trunc, Scheme.pt.map_map]
  rfl

end Jt

open Jt

/-- Equality of morphisms modulo m^s. -/
def JetEq (f g : X ⟶ Y) (x : X) (s : ℕ) : Prop :=
  f.pt (trunc (X.ptOs x) s) = g.pt (trunc (X.ptOs x) s)

variable {f g k : X ⟶ Y} {x : X} {s : ℕ}

lemma jetEq_iff_hom :
    JetEq f g x s ↔
      Sp.map (proj (X.Os x) s) ≫ X.fromSpecStalk x ≫ f =
        Sp.map (proj (X.Os x) s) ≫ X.fromSpecStalk x ≫ g := by
  erw [← Category.assoc, ← Category.assoc]
  exact ⟨congrArg Scheme.pt.hom, Scheme.pt.ext⟩

lemma jetEq_iff_mapOs (y : Y) (e : f x = y) (e' : g x = y) :
    JetEq f g x s ↔
      ∀ a, f.mapOs' x y e a - g.mapOs' x y e' a ∈ maximalIdeal _ ^ s := by
  rw [JetEq, ptOs_trunc _ _ _ _ e, ptOs_trunc _ _ _ _ e',
    (Scheme.ptOs_map_injective _).eq_iff, RingHom.ext_iff]
  exact forall_congr' fun _ => proj_eq ..

namespace JetEq

lemma refl : JetEq f f x s := rfl
lemma symm (h : JetEq f g x s) : JetEq g f x s := Eq.symm h
lemma trans (h : JetEq f g x s) (h' : JetEq g k x s) : JetEq f k x s := Eq.trans h h'

lemma post (h : JetEq f g x s) (p : Y ⟶ Z) :
    JetEq (f ≫ p) (g ≫ p) x s :=
  by rw [JetEq, Scheme.pt.pt_comp, Scheme.pt.pt_comp]; exact congrArg p.pt h

lemma apply (h : JetEq f g x s) (hs : 0 < s) : f x = g x := by
  have := localRing (X.Os x) hs
  unfold JetEq at h
  simpa [support_trunc] using congrArg Scheme.pt.support h

lemma point (h : JetEq f g x s) {t : ℕ} (ht : t ≤ s)
    (p : X.pt R) (hp : p.support = x) :
    f.pt (trunc p t) = g.pt (trunc p t) := by
  rw [← p.ptOs_map_evalOs' x hp, ← map_trunc _ _ ht, Scheme.pt.pt_map, Scheme.pt.pt_map]
  unfold JetEq at h; rw [h]

lemma mono (h : JetEq f g x s) {t : ℕ} (ht : t ≤ s) : JetEq f g x t :=
  h.point ht _ (Scheme.pt.support_ptOs x)

lemma pre (h : JetEq f g x s) (p : Z ⟶ X) (z : Z) (e : p z = x) :
    JetEq (p ≫ f) (p ≫ g) z s := by
  rw [JetEq, Scheme.pt.pt_comp, Scheme.pt.pt_comp, pt_trunc]
  exact h.point le_rfl _ (by simpa)

end JetEq

end OAI.NumberTheory.Transcendence.Modularity.LLC
