module

public import OAI.NumberTheory.Langlands.NearDisc.NearCore
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import Mathlib.Topology.Instances.Matrix

/-!
# Transport near the center of a disc

Interface for the local interpolation step in P7 `cor:varieties`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.NearDisc

open CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory Site

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R]
variable {G : Subgroup (Gp p)} {q : etale.Pt (spec R)}

/-- A point of the base with values in Cp, as an étale probe. -/
abbrev probe (a : R →+* Cp p) : etale.Pt (spec R) :=
  ⟨GeoFld.of (Cp p), sp a⟩

/-- Equivariant analytic family of points, with paths. -/
structure Disc (G : Subgroup (Gp p)) (q : etale.Pt (spec R)) where
  point : D p → R →+* Cp p
  analytic (r : R) : ∃ f : Series p, ∀ x, eval x f = point x r
  equiv (g : G) (x : D p) (r : R) : g • point x r = point (g • x) r
  path (x : D p) : Journey q (probe (point x))

namespace Disc

variable (d : Disc G q)

def step (g : G) (x y : D p) (e : g • x = y) :
    Pt.Step (probe (d.point x)) (probe (d.point y)) where
  σ := sp (MulSemiringAction.toRingHom (Gp p) (Cp p) g.val)
  w := by
    subst y
    change sp _ ≫ sp (d.point x) = sp (d.point (g • x))
    rw [← sp_comp]
    exact congrArg sp (RingHom.ext (d.equiv g x))

/-- Go to x by its path, apply g, return along the path of (g • x). -/
def wheel (g : G) (x : D p) : Loop q :=
  ((d.path x).trans (d.step g x _ rfl).journey).trans (d.path _).symm

/-- Can use in particular when y = x. -/
lemma wheel_eq (g : G) (x y : D p) (e : g • x = y) :
    d.wheel g x = ((d.path x).trans (d.step g x y e).journey).trans (d.path y).symm := by
  subst y
  rfl

section
variable {S : Site} {X : Spc} {a b c t : S.Pt X}

private lemma cancel (u : Journey a b) (v : Journey c b) :
    (u.trans v.symm).trans v = u :=
  Journey.ext fun h x => (v.map h).apply_symm_apply ((u.map h) x)

private lemma chain (u : Journey a b) (v : Journey b c) (w : Journey c t)
    (z : Journey t a) (y : Journey a c) :
    (u.trans (v.trans w)).trans z =
      (y.trans w).trans z * ((u.trans v).trans y.symm) := by
  exact (congrArg (fun f : Journey a c => (f.trans w).trans z)
    (cancel (u.trans v) y)).symm

end

lemma wheel_path (g : G) (x : D p) :
    (d.wheel g x).trans (d.path (g • x)) =
      (d.path x).trans (d.step g x _ rfl).journey :=
  cancel _ _

lemma wheel_mul (g h : G) (x : D p) :
    d.wheel (g*h) x = d.wheel g (h • x) * d.wheel h x := by
  have e := mul_smul g h x
  have j : d.step (g*h) x _ e =
      (d.step h x _ rfl).trans (d.step g (h • x) _ rfl) := by
    apply Pt.Step.ext
    change sp (MulSemiringAction.toRingHom (Gp p) (Cp p) _) =
      sp (MulSemiringAction.toRingHom (Gp p) (Cp p) g.val) ≫
      sp (MulSemiringAction.toRingHom (Gp p) (Cp p) h.val)
    rw [← sp_comp]
    exact congrArg sp (RingHom.ext (mul_smul g.val h.val))
  rw [d.wheel_eq _ _ _ e, j, Pt.Step.journey_trans]
  unfold wheel
  exact chain ..

end Disc

/-- Transport of p-adic or ℓ-adic representations on an affine base,
near the center of any equivariant analytic disc. -/
class API [PeriodRings] : Prop where
  away :
    ∀ {p ℓ n : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
      {R : Type} [CommRing R] {G : Subgroup (Gp p)} {q : etale.Pt (spec R)},
      ℓ ≠ p → etale.PathBase (spec R) → IsOpen (G : Set (Gp p)) →
    ∀ (d : Disc G q) (ρ : Loop q →* Mat n ℚ_[ℓ]),
      Continuous ρ → MatchesAway G (fun g x => ρ (d.wheel g x))
  here :
    ∀ {p n : ℕ} [Fact p.Prime]
      {R : Type} [CommRing R] {G : Subgroup (Gp p)} {q : etale.Pt (spec R)},
      etale.PathBase (spec R) → IsOpen (G : Set (Gp p)) →
    ∀ (d : Disc G q) (ρ : Loop q →* Mat n ℚ_[p]),
      Continuous ρ → MatchesHere G (fun g x => ρ (d.wheel g x))

end OAI.NumberTheory.Langlands.NearDisc
