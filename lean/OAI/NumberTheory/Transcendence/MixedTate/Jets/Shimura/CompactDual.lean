module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.DatumAxioms
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

/-!
# Compact duals and Grassmannian charts

The compact dual of a Siegel adapter can be described by symplectic graph
flags or by the adjoint Hodge filtration. Normalized frames give coordinates
for the two Grassmannian realizations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

section Grassmann

/-- A tuple of subspaces; to describe flags and Grassmannians. -/
abbrev SubspaceTuple (n I : Type) := I → Submodule ℂ (n → ℂ)

/-- Frames in the given dimensions. -/
abbrev Frames (n : Type) {I : Type} (r : I → ℕ) :=
  ∀ i, Matrix n (Fin (r i)) ℂ

variable {I I' : Type} {r : I → ℕ}

def spans (A : Frames n r) : SubspaceTuple n I :=
  fun i => LinearMap.range (A i).mulVecLin

def HasRanks (r : I → ℕ) (t : SubspaceTuple n I) : Prop :=
  ∀ i, Module.finrank ℂ (t i) = r i

/-- A choice of Grassmannian chart: row functionals used to normalize coordinates. -/
abbrev ChartRows (n : Type) {I : Type} (r : I → ℕ) :=
  ∀ i, Matrix (Fin (r i)) n ℂ

def Normalized (w : ChartRows n r) (A : Frames n r) : Prop :=
  ∀ i, w i * A i = 1

def chart (w : ChartRows n r) (S : Set (SubspaceTuple n I)) : Set (Frames n r) :=
  {A | spans A ∈ S ∧ Normalized w A}

/-- Locally closed subset defined over the algebraic numbers. -/
def IsGrassmannVariety (r : I → ℕ) (S : Set (SubspaceTuple n I)) : Prop :=
  (∀ t ∈ S, HasRanks r t) ∧
    ∀ w : ChartRows n r, IsRationalPoint qbar w →
      ∃ Z Z', ZClosed Z ∧ DefinedOver qbar Z ∧ ZClosed Z' ∧
        DefinedOver qbar Z' ∧ chart w S = Z \ Z'

/-- Regular map over the algebraic numbers, given by fractions locally.
Here the inputs can use all frames (not necessarily normalized).
The denominator is nonvanishing at the chosen frame; on its principal open,
the output fits in the target chart. -/
def IsGrassmannRegular (r : I → ℕ) (k : I' → ℕ) {S : Set (SubspaceTuple n I)} {T : Set (SubspaceTuple m I')}
    (f : S → T) : Prop :=
  ∀ (w : ChartRows m k), IsRationalPoint qbar w →
    ∀ (A : Frames n r) (hA : spans A ∈ S) (B : Frames m k),
    spans B = (f ⟨_, hA⟩).val → Normalized w B →
    ∃ (d : Frames n r → ℂ) (p : Frames n r → Frames m k),
      Regular d ∧ EquivariantOver qbar d ∧ Regular p ∧ EquivariantOver qbar p ∧
        d A ≠ 0 ∧
        ∀ (A' : Frames n r) (h : spans A' ∈ S), d A' ≠ 0 →
          let B' := (d A')⁻¹ • p A'
          spans B' = (f ⟨_, h⟩).val ∧ Normalized w B'

structure GrassmannChartAtlas (n I : Type) [Fintype n] (r : I → ℕ) : Prop where
  cover : ∃ W : Set (ChartRows n r), W.Finite ∧ (∀ w ∈ W, IsRationalPoint qbar w) ∧
    ∀ t, HasRanks r t → ∃ w ∈ W, ∃ A, spans A = t ∧ Normalized w A
  unique {w : ChartRows n r} {A B} (ha : Normalized w A) (hb : Normalized w B)
    (h : spans A = spans B) : A = B
  overlap {A : Frames n r} (h : HasRanks r (spans A)) (w : ChartRows n r) :
    (∃ B, spans B = spans A ∧ Normalized w B) ↔ ∀ i, IsUnit (w i * A i)
  transition {S : Set (SubspaceTuple n I)} (h : ∀ t ∈ S, HasRanks r t) :
    IsGrassmannRegular r r (id : S → S)

def move (a : GL n ℂ) (t : SubspaceTuple n I) : SubspaceTuple n I :=
  fun i => (t i).map a.val.mulVecLin

end Grassmann

section Symplectic

abbrev SFlag (g : ℕ) := SubspaceTuple (Idx g) Unit

def sRanks (g : ℕ) : Unit → ℕ := fun _ => g

def graphFrame (τ : Mat g) : Frames (Idx g) (sRanks g) := fun _ => Flags.graph τ

def graphFlag (τ : Mat g) : SFlag g := spans (graphFrame τ)

def symDual (L : Subgroup (GL (Idx g) ℂ)) (τ : Mat g) : Set (SFlag g) :=
  {t | ∃ a ∈ L, move a (graphFlag τ) = t}

def symWindow (a : GL (Idx g) ℂ) : ChartRows (Idx g) (sRanks g) :=
  fun _ => a.val.submatrix Sum.inl id

def inChart (a : GL (Idx g) ℂ) (z : Mat g) : Frames (Idx g) (sRanks g) :=
  fun _ => (a⁻¹).val * Flags.graph z

def readChart (a : GL (Idx g) ℂ) (A : Frames (Idx g) (sRanks g)) : Mat g :=
  -((a.val * A ()).submatrix Sum.inr id)

structure SymplecticGraphCompatibility (L : Subgroup (GL (Idx g) ℂ)) (τ : Mat g) : Prop where
  bridge (a z) (A : Frames (Idx g) (sRanks g)) :
    A ∈ chart (symWindow a) (symDual L τ) ∧ readChart a A = z ↔
    z ∈ Flags.orbit a L τ ∧ inChart a z = A
  flag (a) (z : Mat g) :
    move a (graphFlag τ) = graphFlag z ↔ Flags.Admissible a τ ∧ Flags.act a τ = z
  injective : Function.Injective (graphFlag (g := g))

end Symplectic

section Lie

/-- Hodge filtration (as subspaces of matrices). -/
def filtration (G : Subgroup (GL n ℂ)) (x : HMap n) (p : ℤ) :
    Submodule ℂ (Matrix n n ℂ) :=
  ⨆ pq, ⨆ (_ : p ≤ pq.1), hodgePiece G x pq

/-- Regard matrices as vectors in entry coordinates. -/
def entries : Matrix n n ℂ ≃ₗ[ℂ] (n × n → ℂ) where
  toFun A i := A i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := of fun i j => v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev LieFlag (n : Type) := SubspaceTuple (n × n) (Fin 2)

/-- Hodge flag for the Lie algebra (retain the two steps at 0 and 1). -/
def lieFlag (G : Subgroup (GL n ℂ)) (x : HMap n) : LieFlag n :=
  fun i => (filtration G x i.val).map entries.toLinearMap

def lieRanks (G : Subgroup (GL n ℂ)) (x : HMap n) (i : Fin 2) : ℕ :=
  Module.finrank ℂ (lieFlag G x i)

def adjLinear (a : GL n ℂ) : (n × n → ℂ) →ₗ[ℂ] (n × n → ℂ) where
  toFun v := entries (a.val * entries.symm v * (a⁻¹).val)
  map_add' _ _ := by rw [map_add, mul_add, add_mul, map_add]
  map_smul' _ _ := by rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul]; rfl

def adjMove (a : GL n ℂ) (t : LieFlag n) : LieFlag n :=
  fun i => (t i).map (adjLinear a)

/-- Compact dual via the Lie algebra, in Grassmannian coordinates. -/
def lieDual (G : Subgroup (GL n ℂ)) (x : HMap n) : Set (LieFlag n) :=
  {t | ∃ a ∈ G, adjMove a (lieFlag G x) = t}

end Lie

/-- Acting on the base point, landing in the real orbit. -/
def orbitMap (G : Subgroup (GL n ℂ)) (x : HMap n)
    (a : {a : GL n ℂ // a ∈ G ∧ IsRationalPoint ℝ a}) : realOrbit G x :=
  ⟨conjH a.val x, _, a.prop.1, a.prop.2, rfl⟩

/-- Compatibility on compact dual and on Borel-embedded domain. -/
structure CompactDualEquivalence (A : Adapter G x g)
    (e : symDual A.H A.base ≃ lieDual G x) : Prop where
  regular : IsGrassmannRegular (sRanks g) (lieRanks G x) e
  regular_symm : IsGrassmannRegular (lieRanks G x) (sRanks g) e.symm
  move {a b} (ha : a ∈ G) (hb : b ∈ A.H)
    (h : A.M.left.proj a = A.M.right.proj b)
    (t : symDual A.H A.base) :
    ∃ t', t'.val = move b t.val ∧ (e t').val = adjMove a (e t).val
  domain (t : loc A.D) :
    ∃ z, z.val = graphFlag t.val ∧ (e z).val = lieFlag G (A.ident t).val

structure AdapterProperties (A : Adapter G x g) : Prop where
  compact : IsGrassmannVariety (lieRanks G x) (lieDual G x)
  sym : IsGrassmannVariety (sRanks g) (symDual A.H A.base)
  sym_eq (t : loc A.D) : symDual A.H t.val = symDual A.H A.base
  orbit_eq (t : loc A.D) (a) : Flags.orbit a A.H t.val = Flags.orbit a A.H A.base
  sym_k (t : loc A.D) (a) (ha : IsRationalPoint qbar a) :
    DefinedOver qbar (Flags.orbit a A.H t.val)
  center (t : loc A.D) (a : A.H) (ha : a ∈ Subgroup.center A.H) :
    Flags.Fixes a.val t.val
  compat : ∃ e, CompactDualEquivalence A e
  topology : Continuous (orbitMap G x) ∧ IsOpenMap (orbitMap G x)
  abelian : AbelianLike G x
  subdata {L y} (d : Subdatum G x L y) : AbelianLike L y

/-- Grassmannian coordinates and their compatibility with Shimura domains. -/
structure CompactDualTheory : Prop where
  grass (n I : Type) [Fintype n] [Finite I] (r : I → ℕ) : GrassmannChartAtlas n I r
  graph {g : ℕ} (L : Subgroup (GL (Idx g) ℂ)) (τ : Mat g) : SymplecticGraphCompatibility L τ
  lie {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (d : QRed G) : DefinedOver ℚ (lieOf G : Set (Matrix n n ℂ))
  steps {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {x} (d : Datum G x) :
    (∀ p < 0, filtration G x p = (lieOf G).toSubmodule) ∧
      (∀ p > 1, filtration G x p = ⊥)
  equivariant {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {x} (d : Datum G x) {a} (ha : a ∈ G) :
    lieFlag G (conjH a x) = adjMove a (lieFlag G x)
  adapter {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {x g} (A : Adapter G x g) : AdapterProperties A

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura
