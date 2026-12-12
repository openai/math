module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum

/-!
# Shimura datum axioms

For a reductive group over ℚ, the adjoint Hodge spaces form an internal direct sum.
A central projection with kernel the center transfers the Cartan condition and
the condition that the Hodge map is nontrivial on every ℚ-simple factor.
The standard Siegel datum satisfies these conditions on both signs of its domain.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

/-- The adjoint Hodge space of bidegree `(p, q)`. -/
def hodgePiece (G : Subgroup (GL n ℂ)) (x : HMap n) (pq : ℤ × ℤ) :
    Submodule ℂ (Matrix n n ℂ) where
  carrier := {A | A ∈ lieOf G ∧ ∀ s,
    (x s).val * A * ((x s)⁻¹).val =
      ((s.1 : ℂ) ^ (-pq.1) * (s.2 : ℂ) ^ (-pq.2)) • A}
  zero_mem' := ⟨(lieOf G).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨(lieOf G).add_mem ha hb, fun s => by rw [mul_add, add_mul, ea, eb, smul_add]⟩
  smul_mem' := by
    rintro c _ ⟨ha, ea⟩
    exact ⟨(lieOf G).smul_mem c ha, fun s => by
      rw [mul_smul_comm, smul_mul_assoc, ea, smul_comm]⟩

/-- A connected Q-group is Q-simple for our purpose if nontrivial with
no proper nontrivial connected normal Q-subgroup. We will only test
adjoint factors. -/
def IsQSimple (G : Subgroup (GL n ℂ)) : Prop :=
  G ≠ ⊥ ∧
    ∀ K ≤ G, ZClosed (SetLike.coe K) → DefinedOver ℚ (SetLike.coe K) →
      ZConnected (SetLike.coe K) → G ≤ Subgroup.normalizer (SetLike.coe K) →
      K = ⊥ ∨ K = G

/-- A direct factor projection. -/
structure IsDirectFactorProjection {G : Subgroup (GL n ℂ)} (f : G →* GL n ℂ) : Prop where
  regular : Regular f
  rat : RationalOn ℚ f
  sub : f.range ≤ G
  fixes : ∀ a : G, a.val ∈ f.range → f a = a.val
  centralizes : ∀ a ∈ f.range, ∀ b ∈ f.ker, Commute a b.val

def SV3 (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  ∀ f : G →* GL n ℂ, IsDirectFactorProjection f → IsQSimple f.range →
    ¬ (∀ s, extendGL f (x s) = 1)

def SV2 (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  let a := x deligneI
  a * a = 1 ∧ IsCompact {u | u ∈ G ∧ a * twist cc u * a⁻¹ = u}

abbrev IsAdjointProjection {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
    (p : CentralProj G H) : Prop :=
  p.hom.ker = Subgroup.center G

/-- Isomorphism of data over Q. -/
def IsDatumIso (G : Subgroup (GL n ℂ)) (x : HMap n)
    (H : Subgroup (GL m ℂ)) (z : HMap m) : Prop :=
  ∃ (p : CentralProj G H) (q : CentralProj H G),
    (∀ a ∈ G, q.proj (p.proj a) = a) ∧
      (∀ a ∈ H, p.proj (q.proj a) = a) ∧ p.push x ∈ realOrbit H z

/-- Standard Siegel datum's class membership. -/
def InSiegelDoubleDomain (x : HMap (Idx g)) : Prop :=
  ∃ T : EndMat g, (Valid T ∨ Valid (-T)) ∧ ∀ s, (x s).val = hMatrix (cx T) s

structure AdjointDatumProperties (G : Subgroup (GL n ℂ)) (x : HMap n)
    (p : CentralProj G H) : Prop where
  qred : QRed H
  center : Subgroup.center H = ⊥
  sv2 : Cartan G x ↔ SV2 H (p.push x)
  sv3 : NoTrivial G x ↔ SV3 H (p.push x)
  datum : Datum G x → Datum H (p.push x)
  iso_iff {l l' : Type} [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l']
    {K : Subgroup (GL l ℂ)} {L : Subgroup (GL l' ℂ)} {z : HMap l}
    (d : QRed K) (h : HodgeMap K z) (q : CentralProj K L) (hq : IsAdjointProjection q) :
    SameAdjoint G x K z ↔ IsDatumIso H (p.push x) L (q.push z)

structure ReductiveGroupTheory (G : Subgroup (GL n ℂ)) : Prop where
  adjoint : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (H : Subgroup (GL m ℂ)) (p : CentralProj G H), QRed H ∧ IsAdjointProjection p
  projection {m : Type} [Fintype m] [DecidableEq m] {H : Subgroup (GL m ℂ)}
    (p : CentralProj G H) (hp : IsAdjointProjection p) {x} (hx : HodgeMap G x) :
    AdjointDatumProperties G x p
  direct (f : G →* GL n ℂ) (h : IsDirectFactorProjection f) :
    QRed f.range ∧ QRed (f.ker.map G.subtype)
  universal {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
    {H : Subgroup (GL m ℂ)} (p : CentralProj G H)
    (f : G →* GL l ℂ) (hf : Regular f) (hr : RationalOn ℚ f) (h : p.hom.ker ≤ f.ker) :
    ∃ q : H →* GL l ℂ, Regular q ∧ RationalOn ℚ q ∧ ∀ a, extendGL q (p.hom a) = f a
  embed {ι : Type} [Finite ι] {m : ι → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (f : G →* ∀ i, GL (m i) ℂ) (hf : Regular f) (hr : RationalOn ℚ f)
    (hinj : Function.Injective f) :
    ZClosed (Set.range f) ∧ DefinedOver ℚ (Set.range f) ∧
      ∃ r : f.range → GL n ℂ, Regular r ∧ RationalOn ℚ r ∧ ∀ a, r (f.rangeRestrict a) = a.val

/-- Hodge decomposition, adjoint quotients, and the axioms for the Siegel datum. -/
structure ShimuraAxioms : Prop where
  weight {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (d : QRed G) {x} (hx : HodgeMap G x) :
    iSupIndep (hodgePiece G x) ∧ (⨆ pq, hodgePiece G x pq) = (lieOf G).toSubmodule
  group {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (d : QRed G) : ReductiveGroupTheory G
  siegel (g : ℕ) :
    ∃ (G : Subgroup (GL (Idx g) ℂ)) (x : HMap (Idx g)),
      (∀ a, a ∈ G ↔ IsGSp a) ∧ Datum G x ∧ realOrbit G x = {y | InSiegelDoubleDomain y}
  unit {g : ℕ} {T : EndMat g} (h : Valid T ∨ Valid (-T)) (s) :
    IsUnit (hMatrix (cx T) s)
  mt_minimal {n : Type} [Fintype n] [DecidableEq n] (x : HMap n) :
    IsLeast {G : Subgroup (GL n ℂ) | ZClosed (SetLike.coe G) ∧
      DefinedOver ℚ (SetLike.coe G) ∧ ∀ s, x s ∈ G} (mt x)

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura
