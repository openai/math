module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupOp

/-!
# Lefschetz statements: Betti cohomology

The complex-coefficient Lefschetz statement and an application of
Hodge–Riemann to restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.PSpace

section
variable {R S X Y : Type} [CommRing R] [CommRing S] [TopologicalSpace X] [TopologicalSpace Y]

/-- Singular cup in `CupOp` form. -/
def cupOp (R X : Type) [CommRing R] [TopologicalSpace X] : CupOp R (fun i => cohom R X i) := ⟨cupH⟩

@[simp] lemma cupOp_cup {i j k : ℤ} (h : i+j=k) : (cupOp R X).cup h = cupH h := rfl

lemma cupOp_pull (f : C(X,Y)) : (cupOp R Y).Maps (cupOp R X) (fun i => pullH R f i) :=
  fun _ _ _ h => pullH_cupH f h

lemma cupOp_post (f : R →+* S) :
    (cupOp R X).Maps (cupOp S X) (fun i => (post X f.toAddMonoidHom).H i) :=
  fun _ _ _ h => post_cupH f h

end

/-- For a smooth pure-dimensional closed subscheme of projective space,
there's a class on the ambient restricting to satisfy Hard Lefschetz. -/
def ProjectiveLefschetz : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ) {ι : Type} [Finite ι]
    {X : SchFT K} (e : X ⟶ rel ι (Sp K)) (d : ℕ),
    Smooth X.π → (∀ x, X.π.rdim x = d) → IsClosedImmersion e.hom →
    ∃ z, (cupOp ℂ _).HardLefschetz d (pullH ℂ (e.an (Sp.pt s)) 2 z)

section

variable {K : Type} [Field K] (s : K →+* ℂ) {Y S : SchFT K} (i : Y ⟶ S) (r : ℕ)

structure RichImage : Prop where
  top : Nonempty (Y.pt (Sp.pt s)) →
    ∃ z, pullH ℚ (i.an (Sp.pt s)) (2*(r:ℤ)) z ≠ 0
  middle :
    Function.Surjective (pullH ℚ (i.an (Sp.pt s)) ((r:ℤ)-2)) →
    let im := LinearMap.range (pullH ℚ (i.an (Sp.pt s)) r)
    ∀ x ∈ im, (∀ y ∈ im, cupH (two_mul (r:ℤ)).symm x y = 0) → x = 0

end

/-- Non-degeneracy on ambient cohomology under an ambient-class
hypothesis (surjectivity in degree two less). Also nonvanishing of top image. -/
def RichRestriction : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ) {ι : Type} [Finite ι]
    {Y S : SchFT K} (i : Y ⟶ S) (e : S ⟶ rel ι (Sp K)) (r : ℕ),
    Smooth Y.π → (∀ x, Y.π.rdim x = r) → IsClosedImmersion (i ≫ e).hom →
    RichImage s i r

end OAI.NumberTheory.Transcendence.Betti
