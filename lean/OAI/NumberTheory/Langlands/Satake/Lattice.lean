module

public import OAI.NumberTheory.Langlands.Satake.Echelon
public import OAI.NumberTheory.Langlands.MaxK
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Coset representatives for minuscule Hecke operators

We connect `Cell`, defined via residue subspaces, with the coset space via
the column lattice. Multiplication on the left by an element of GL(O)
permutes these cosets. We construct triangular representatives as integral
shears times coordinate diagonals.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open IsLocalRing

namespace OAI.NumberTheory.Langlands.Satake

open MGL (fromIntegers maxK diag)

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

local notation "𝓞" => integers K

lemma colLattice_mul (a g : MGL n K) :
    colLattice (a * g) = (a.val *ᵥ ·) '' colLattice g := by
  simp [colLattice, ← Set.range_comp, Function.comp_def, Matrix.mulVec_mulVec]

lemma norm_le_one_of_subset {g : MGL n K} (h : colLattice g ⊆ colLattice 1)
    (i j : Fin n) : ‖g.val i j‖ ≤ 1 := by
  have hm : (fun i => g.val i j) ∈ colLattice g := by
    refine ⟨Pi.single j 1, ?_⟩
    have he : (fun i => (((Pi.single j 1 : Fin n → 𝓞) i : 𝓞) : K)) = Pi.single j 1 := by
      ext k; by_cases hk : k = j <;> simp [hk]
    dsimp only
    rw [he]
    ext; simp
  obtain ⟨v, hv⟩ := h hm
  simp only [Units.val_one, Matrix.one_mulVec] at hv
  rw [← congrFun hv i]
  exact (v i).prop

lemma inv_mul_mem {g g' : MGL n K} (h : colLattice g = colLattice g') :
    g⁻¹ * g' ∈ maxK n K := by
  have aux {x y : MGL n K} (he : colLattice x = colLattice y) :
      colLattice (x⁻¹ * y) ⊆ colLattice 1 := by
    rw [colLattice_mul, ← he, ← colLattice_mul, inv_mul_cancel]
  rw [MGL.mem_maxK_iff, mul_inv_rev, inv_inv]
  exact ⟨norm_le_one_of_subset (aux h), norm_le_one_of_subset (aux h.symm)⟩

def Cell.move (a : MGL n (resField K)) (W : Cell n K r) : Cell n K r where
  sub := W.sub.map a.val.mulVecLin
  rk := by
    have he := (((Matrix.GeneralLinearGroup.toLin a).toLinearEquiv).submoduleMap W.sub).finrank_eq
    exact (congrArg (· + r) he.symm).trans W.rk

lemma Cell.move_one (W : Cell n K r) : W.move 1 = W := by
  apply Cell.ext
  apply Submodule.ext
  intro v
  simp [Cell.move]

lemma Cell.move_mul (a b : MGL n (resField K)) (W : Cell n K r) :
    W.move (a * b) = (W.move b).move a := by
  apply Cell.ext
  apply Submodule.ext
  intro v
  simp [Cell.move, Matrix.mulVec_mulVec]

def mover (a : MGL n 𝓞) : Cell n K r ≃ Cell n K r where
  toFun := Cell.move (MGL.map (residue 𝓞) a)
  invFun := Cell.move (MGL.map (residue 𝓞) a⁻¹)
  left_inv W := by rw [← Cell.move_mul, ← map_mul, inv_mul_cancel, map_one, W.move_one]
  right_inv W := by rw [← Cell.move_mul, ← map_mul, mul_inv_cancel, map_one, W.move_one]

lemma lattice_mapsTo (a : MGL n 𝓞) (W : Cell n K r) :
    Set.MapsTo ((fromIntegers n K a).val *ᵥ ·) W.lattice (mover a W).lattice := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨a.val *ᵥ v, ?_, ?_⟩
  · refine ⟨fun i => residue 𝓞 (v i), hv, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct]
  · ext i
    simp [Matrix.mulVec, dotProduct, MGL.val_fromIntegers_apply]

lemma lattice_mover (a : MGL n 𝓞) (W : Cell n K r) :
    (mover a W).lattice = ((fromIntegers n K a).val *ᵥ ·) '' W.lattice := by
  refine Set.Subset.antisymm ?_ (lattice_mapsTo a W).image_subset
  intro v hv
  have hm := lattice_mapsTo (a⁻¹) _ hv
  rw [show mover (a⁻¹) (mover a W) = W from (mover a).left_inv W] at hm
  refine ⟨_,hm,?_⟩
  simp [Matrix.mulVec_mulVec]

open Echelon

def coordinate (J : subsets n r) : Cell n K r where
  sub := plane _ J.val
  rk := by
    have hm : miss (plane (resField K) J.val) = J.val := by
      ext i
      rw [mem_miss]
      constructor
      · intro h
        by_contra hi
        have := h _ (single_mem_plane hi) fun j hj => Pi.single_eq_of_ne hj.ne' _
        simp at this
      · exact fun hi _ hv _ => hv i hi
    have := finrank_add (plane (resField K) J.val)
    rwa [hm, mem_subsets.mp J.prop] at this

variable [LocalFld K]

/-- Uniformizer at the positions J. -/
def step (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (J : Finset (Fin n)) : MGL n K :=
  diag fun i => if i ∈ J then uniformizer K else 1

private lemma step_mulVec (J : Finset (Fin n)) (v : Fin n → 𝓞) (i) :
    ((step K J).val *ᵥ fun j => (v j : K)) i =
      ((if i ∈ J then uniformizerInt K * v i else v i : 𝓞) : K) := by
  by_cases hi : i ∈ J <;> simp [step, Matrix.mulVec_diagonal, hi]

private lemma unif_dvd {x : 𝓞} : uniformizerInt K ∣ x ↔ residue 𝓞 x = 0 := by
  rw [residue_eq_zero_iff]
  rw [integers.dvd_iff, coe_uniformizerInt, ord_uniformizer, ← pow_one (maximalIdeal _),
    integers.mem_maximalIdeal_pow, Nat.cast_one]

lemma lattice_step (J : subsets n r) :
    colLattice (step K J.val) = (coordinate J).lattice := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨fun i => if i ∈ J.val then uniformizerInt K * v i else v i, ?_,
      funext fun i => (step_mulVec _ v i).symm⟩
    intro i hi
    exact unif_dvd.mp (by simp only [ite_eq_left hi]; exact dvd_mul_right _ _)
  · rintro _ ⟨w,hw,rfl⟩
    have h (i) : ∃ x : 𝓞, w i = if i ∈ J.val then uniformizerInt K * x else x := by
      by_cases hi : i ∈ J.val
      · simp only [ite_eq_left hi]
        exact unif_dvd.mpr (hw i hi)
      · exact ⟨_,(ite_eq_right hi).symm⟩
    choose v hv using h
    exact ⟨v, funext fun i => (step_mulVec _ v i).trans (congrArg _ (hv i).symm)⟩

def shearInt (p : Ech n K r) : MGL n 𝓞 :=
  shear fun i => (residue_surjective (p.2 i)).choose

omit [LocalFld K] in
lemma param_eq_mover (p : Ech n K r) :
    param p = mover (shearInt p) (coordinate p.1) := by
  have he : MGL.map (residue 𝓞) (shearInt p) = shear p.2 := by
    rw [shearInt, map_shear]
    exact congrArg shear (funext fun i => (residue_surjective (p.2 i)).choose_spec)
  change param p = Cell.move _ _
  rw [he]
  rfl

def echU (p : Ech n K r) : MGL n K :=
  fromIntegers n K (shearInt p)

/-- A triangular minuscule representative. -/
def triangular (p : Ech n K r) : MGL n K :=
  echU p * step K p.1.val

omit [LocalFld K] in
lemma echU_mem_maxK (p : Ech n K r) : echU p ∈ maxK n K :=
  MGL.fromIntegers_mem_maxK _

lemma lattice_triangular (p : Ech n K r) :
    colLattice (triangular p) = (param p).lattice := by
  rw [triangular, colLattice_mul, lattice_step p.1, param_eq_mover, lattice_mover]
  rfl

lemma Cell.colLattice_rep (W : Cell n K r) : colLattice W.rep = W.lattice := by
  have h : ∃ g, colLattice g = W.lattice := by
    obtain ⟨p,rfl⟩ := param.surjective W
    exact ⟨_,lattice_triangular p⟩
  rw [Cell.rep, dite_eq_left h]
  exact h.choose_spec

omit [LocalFld K] in
lemma echU_of_not_mem (p : Ech n K r) {i j : Fin n} (h : (i,j) ∉ pairs p.1.val) :
    (echU p).val i j = if i = j then 1 else 0 := by
  rw [echU, MGL.val_fromIntegers_apply, shearInt, shear_apply, dite_eq_right h, add_zero]
  split <;> rfl

end OAI.NumberTheory.Langlands.Satake
