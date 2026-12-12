module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.Analysis.PermutationMatrix


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Matrix Equiv

section PermutationMatrix

variable {X : Type} [Fintype X] [DecidableEq X]

def pm (R : Type*) [CommRing R] : Perm X →* GL X R := permMatrixHom.toHomUnits

variable {R R' : Type*} [CommRing R] [CommRing R']

lemma pm_val (σ : Perm X) : (pm R σ).val = σ.pmat R := rfl

lemma map_pm (σ : Perm X) (f : R →+* R') : GeneralLinearGroup.map f (pm R σ) = pm R' σ :=
  Units.ext (σ.pmat_map f)

end PermutationMatrix

namespace Rect

/-- Index type of one operator input (or output):
main, external, then sector and/or modes. -/
abbrev Ax (M E S : Type) := (M × E) × S

/-- Index type with one more set of external registers and modes. -/
abbrev Page (M E S : Type) := Ax M E S × (E × S)

variable {M E S : Type}

/-- Exchange external registers **and modes**, leaving main alone. -/
def swap : Perm (Page M E S) where
  toFun z := (((z.1.1.1, z.2.1), z.2.2), z.1.1.2, z.1.2)
  invFun z := (((z.1.1.1, z.2.1), z.2.2), z.1.1.2, z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma swap_inv : (swap : Perm (Page M E S))⁻¹ = swap := rfl

/-- Change main. -/
def turn (g : Perm M) : Perm (Ax M E S) :=
  prodCongr (g.prodCongr (.refl _)) (.refl _)

def translate (g : Perm M) : Perm (Page M E S) :=
  (turn g).prodCongr (.refl _)

/-- Permutation just before the core action. -/
def pre (side : Bool) : Perm (Page M E S) := cond side swap 1

/-- Permutation just after the core action. -/
def post (g : Perm M) (side : Bool) : Perm (Page M E S) :=
  cond side (translate g * swap) 1

/-- The permutation version of the rectangle operation.

`false`: act on main and copy 1.

`true`: act on main and copy 2, then on main by `g`. -/
def opPerm (p : Perm (Ax M E S)) (g : Perm M) (side : Bool) : Perm (Page M E S) :=
  post g side * p.prodCongr (Equiv.refl _) * pre side

lemma opPerm_false (p : Perm (Ax M E S)) (g : Perm M) :
    opPerm p g false = p.prodCongr (Equiv.refl _) := rfl

lemma opPerm_true (p : Perm (Ax M E S)) (g : Perm M) :
    opPerm p g true = translate g * swap * p.prodCongr (Equiv.refl _) * swap := rfl

/-! ## Matrix action -/

variable [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]
  {R R' : Type*} [CommRing R] [CommRing R']

/-- The rectangle operation on the given side.

`false`: apply on main and copy 1.

`true`: apply on main and copy 2, then act on main by `g`. -/
def op (u : GL (Ax M E S) R) (g : Perm M) (side : Bool) : GL (Page M E S) R :=
  pm R (post g side) * Groups.glTens (u, 1) * pm R (pre side)

variable (u : GL (Ax M E S) R) (g : Perm M) (side : Bool)

lemma op_false : op u g false = Groups.glTens (u, 1) := by
  simp [op, post, pre]

lemma op_true :
    op u g true =
    pm R (translate g) * pm R swap * Groups.glTens (u, 1) * pm R swap := by
  rw [← map_mul]; rfl

lemma op_perm (p : Perm (Ax M E S)) :
    op (pm R p) g side = pm R (opPerm p g side) := by
  have he : pm R (p.prodCongr (Equiv.refl (E × S))) = Groups.glTens (pm R p, 1) := by
    apply Units.ext
    simp [pm_val, pmat_prodCongr]
  rw [op, opPerm, map_mul, map_mul, he]

lemma map_op (f : R →+* R') :
    GeneralLinearGroup.map f (op u g side) =
      op (GeneralLinearGroup.map f u) g side := by
  rw [op, op, map_mul, map_mul, Groups.map_glTens, map_one, map_pm, map_pm]

end Rect

/-! ## Sectors

Sector-dependent operations on labels. Only the permutation on main and
external coordinates varies, not their identification.
-/

variable {X : Type}

/-- Two sectors, with optional spectator mode register of type `d`. -/
def sector (d : Type) (p : Bool → Perm X) : Perm (X × (Bool × d)) :=
  prodCongrLeft (fun s => p s.1)

lemma sector_apply (d : Type) (p : Bool → Perm X) (z : X × (Bool × d)) :
    sector d p z = (p z.2.1 z.1, z.2) :=
  rfl

lemma sector_one (d : Type) : sector d (fun _ => (1 : Perm X)) = 1 :=
  rfl

lemma sector_mul (d : Type) (p q : Bool → Perm X) :
    sector d (fun b => p b * q b) = sector d p * sector d q :=
  rfl

lemma sector_inv (d : Type) (p : Bool → Perm X) :
    sector d (fun b => (p b)⁻¹) = (sector d p)⁻¹ :=
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
