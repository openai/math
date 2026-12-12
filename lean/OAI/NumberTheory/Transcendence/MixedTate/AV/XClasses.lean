module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XGlobal
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm
public import OAI.NumberTheory.Transcendence.MixedTate.AV.MotiveCell
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore

/-!
# de Rham classes from invariant differentials

The ordinary map from the Lie dual works equally for relative cohomology:
take the second component of the cocycle zero, using closedness and
étaleness of markers.

We also define the de Rham map associated to a vector extension (of a
group or 1-motive). It fits a triangle with the ordinary maps. This will be
an isomorphism when the extension is universal.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Cell Geo Opposite Module

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

variable {k : Type} [Field k]

open Classical in
/-- Inverse pull, for maps inducing a bijection on HD. -/
def Cell.unpullD (i : ℤ) {X Y : Cell (SchFT k)} (f : X ⟶ Y) :
    X.HD i →ₗ[k] Y.HD i :=
  if h : Function.Bijective (pullD i f) then
    (LinearEquiv.ofBijective (pullD i f) h).symm.toLinearMap else 0

lemma Cell.pullD_unpullD {i} {X Y : Cell (SchFT k)} {f : X ⟶ Y}
    (h : Function.Bijective (pullD i f)) (x) :
    pullD i f (unpullD i f x) = x := by
  rw [unpullD, dite_eq_left h]
  exact (LinearEquiv.ofBijective _ h).apply_symm_apply x

variable [CharZero k]

namespace AGp

variable (G : AGp (Sp k))

local notation "Ω" => Functor.obj (NΓ k) (op G.alg)

def invariantCycle : Dual k G.ratLie →ₗ[k] (Ω).cycleSub k 1 :=
  G.invariantForm.codRestrict _ G.cycle_invariantForm

/-- Class of an invariant differential. -/
def invariantD : Dual k G.ratLie →ₗ[k] (single G.alg).HD 1 :=
  G.alg.formsD 1 ∘ₗ (Ω).clLinear k 1 ∘ₗ G.invariantCycle

lemma invariantD_apply (ℓ) :
    G.invariantD ℓ = G.alg.formsD 1 ((Ω).cl (G.invariantForm ℓ)) := rfl

variable {D : SchFT k} [Etale D.π]

/-- Relative class of an invariant differential. -/
def invariantRelD (j : D ⟶ G.alg) :
    Dual k G.ratLie →ₗ[k] (Cell.pair j).HD 1 :=
  pairFormMapOne j ∘ₗ G.invariantCycle

lemma invariantRelD_apply (j : D ⟶ G.alg) (ℓ) :
    G.invariantRelD j ℓ = pairForm j 1 (G.invariantForm ℓ) 0 := rfl

variable {G} {H : AGp (Sp k)}

lemma pullD_invariantD (f : G ⟶ H) (ℓ) :
    pullD 1 (singleMap f.alg) (H.invariantD ℓ) = G.invariantD (ℓ.comp (f.d _)) := by
  rw [invariantD_apply, SFT.pullD_formsD, Cx.Hom.H_cl _ (H.cycle_invariantForm _),
    map_invariantForm]
  rfl

lemma pullD_invariantRelD (f : G ⟶ H) (j : D ⟶ G.alg)
    {D' : SchFT k} [Etale D'.π] (j' : D' ⟶ H.alg) (a : D ⟶ D')
    (h : a ≫ j' = j ≫ f.alg) (ℓ) :
    pullD 1 (pairMap j j' a f.alg h) (H.invariantRelD j' ℓ) =
    G.invariantRelD j (ℓ.comp (f.d _)) := by
  rw [invariantRelD_apply, pullD_pairForm _ _ _ h
    (pairFormCycle_one _ (H.cycle_invariantForm _)), map_zero, map_invariantForm]
  rfl

/-- Class via vector extension. -/
def VecExt.deRham (E : G.VecExt) :
    Dual k E.total.ratLie →ₗ[k] (single G.alg).HD 1 :=
  unpullD 1 (singleMap E.p.alg) ∘ₗ E.total.invariantD

end AGp

/-- Class via vector extension. -/
def OneMotive.VecExt.deRham {M : OneMotive k} (E : M.VecExt) :
    Dual k E.total.ratLie →ₗ[k] M.cell.HD 1 :=
  unpullD 1 E.cellMap ∘ₗ E.total.invariantRelD (SFT.markMap E.markers)

end OAI.NumberTheory.Transcendence
