module

public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Marked lattices

Paper 4 compression. Space `V ι` with a finite list of axes (sup norm).
Marks/tags in a finite additive group `B`. An ML is simply an additive
subgroup of this product; `IsML` specifies a full lattice projecting
injectively, no condition of surjectivity onto marks. `J.vol` is the
projected covolume **times** the number of marks.

Here and below the index type for a lattice basis is normally the index type
of coordinate axes (thus a basis is conveniently a linear equivalence of
`V ι`); the two uses are conceptually independent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

/-- Real coordinates on axes. -/
abbrev V (ι : Type) := ι → ℝ

/-- Ambient product with tags. -/
abbrev G (ι B : Type) := V ι × B

abbrev ML (ι B : Type) [AddCommGroup B] := AddSubgroup (G ι B)

variable {ι ι' B B' : Type} [AddCommGroup B] [AddCommGroup B']

def ML.proj (J : ML ι B) : Submodule ℤ (V ι) :=
  (J.map (AddMonoidHom.fst _ _)).toIntSubmodule

class IsML (J : ML ι B) : Prop where
  inj : Set.InjOn Prod.fst (J : Set (G ι B))
  discrete : DiscreteTopology J.proj
  span_top : Submodule.span ℝ (J.proj : Set (V ι)) = ⊤

attribute [instance] IsML.discrete

instance [Fintype ι] (J : ML ι B) [IsML J] : IsZLattice ℝ J.proj where
  span_top := IsML.span_top

def ML.vol [Fintype ι] (J : ML ι B) : ℝ :=
  Nat.card B * ZLattice.covolume J.proj


/-- Basis: the projected lattice equals L(ℤ^ι). -/
def ML.IsBasis (J : ML ι B) (L : V ι ≃ₗ[ℝ] V ι) : Prop :=
  ∀ x, L x ∈ J.proj ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i

/-- Transport on coordinates and tags. -/
def move (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') : G ι B ≃+ G ι' B' :=
  L.toAddEquiv.prodCongr e

@[simp] lemma move_fst (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') (x : G ι B) :
    (move L e x).1 = L x.1 := rfl
@[simp] lemma move_snd (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') (x : G ι B) :
    (move L e x).2 = e x.2 := rfl

def ML.push (J : ML ι B) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') : ML ι' B' :=
  J.map (move L e).toAddMonoidHom


@[simp] lemma ML.move_mem_push (J : ML ι B) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') (x : G ι B) :
    move L e x ∈ J.push L e ↔ x ∈ J := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rwa [← (move L e).injective h]

/-- Restrict `move` to a lattice. -/
def ML.moveEquiv (J : ML ι B) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') : J ≃+ J.push L e where
  toFun x := ⟨move L e x, (ML.move_mem_push ..).mpr x.property⟩
  map_add' _ _ := Subtype.ext (map_add (move L e) _ _)
  invFun y := ⟨(move L e).symm y, (J.move_mem_push L e _).mp (by
    rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv _ := Subtype.ext (AddEquiv.symm_apply_apply ..)
  right_inv _ := Subtype.ext (AddEquiv.apply_symm_apply ..)

@[simp] lemma ML.moveEquiv_val (J : ML ι B) (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B') (x : J) :
    (J.moveEquiv L e x : G ι' B') = move L e x := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
