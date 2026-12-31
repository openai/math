module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Glass

/-! Each Batten coordinate lies in a Galois-permuted basis. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten

open ArithmeticShtukas.Pulse
open Matrix hiding mul_inv_rev
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

abbrev Bases (S : FieldSetup F) := S.Rows ℤ × S.Rows ℤ

/-- Propagate one embedding's basis across its conjugates. -/
def repeatAt (e : S.Emb) : Bases S →* Bases S where
  toFun g := (fun _ => g.1 e, fun _ => g.2 e)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma select_repeatAt (g : Bases S) (e e' : S.Emb) (a : Part) :
    S.select a (repeatAt e g) e' = S.select a g e := by cases a <;> rfl

lemma splitW_repeatAt (g : Bases S) (e : S.Emb) (σ : Gal(S.E/ℚ)) (i j : S.Main) :
    S.splitW (repeatAt e g) (S.colorPerm σ i) (S.colorPerm σ j) =
      S.splitW (repeatAt e g) i j := by
  rw [S.splitW_apply, S.splitW_apply, S.colorPerm_apply, S.colorPerm_apply]
  simp [select_repeatAt]

/-- All rows simultaneously at a chosen basis. -/
def coord (g : Bases S) : GL S.Main S.E :=
  mg (Int.castRingHom _) (S.splitW g⁻¹) * S.B


lemma coord_apply (g : Bases S) (i j : S.Main) :
    coord g i j = ∑ k, (S.splitW g⁻¹ i k : S.E) * S.B k j := rfl

def lines (g : Bases S) (i : S.Main) : Lines S.Main S.E where
  coeff := coord (repeatAt (S.idxEmb i.2.2) g)
  perm := S.colorPerm
  law σ u v := by
    rw [coord_apply, coord_apply, map_sum, ← Equiv.sum_comp (S.colorPerm σ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, ←map_inv, splitW_repeatAt, S.B_colorPerm]

lemma row_lines (g : Bases S) (i j : S.Main) :
    (lines g i).coeff i j = coord g i j := by
  rw [lines, coord_apply, coord_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←map_inv, S.splitW_apply, S.splitW_apply, select_repeatAt]

variable {p : Nat.Primes}


lemma map_coord (g : Bases S) {R : Type} [CommRing R] (f : S.E →+* R) :
    mg f (coord g) =
      mg (Int.castRingHom _) (S.splitW g⁻¹) * mg f S.B := by
  rw [coord, map_mul, mul_left_inj]
  ext i j
  exact map_intCast f _

lemma same_coord (hp : S.Pristine p) (v : AbovePrime S.E p) (g : Bases S) :
    Same (mg (algebraMap _ v.1.Comp) (coord g)) 1 := by
  have h (g : GL S.Main ℤ) : Whole (mg (Int.castRingHom v.1.Comp) g) :=
    fun i j => IsUltrametricDist.norm_intCast_le_one _ (g i j)
  rw [map_coord]
  apply ((hp.B v).mul_left _).trans
  rw [mul_one]
  constructor
  · rw [mul_one, ←map_inv]
    exact h _
  · rw [inv_one, one_mul]
    exact h _

lemma fr_coord (g : Bases S) {P : PlaceTower} {l : S.Scope p}
    (X : P.Lens S.split l.v) (hl : l.τ = P.cast S.split l.v) :
    mg X.fr.toRingHom (mg (algebraMap _ _) (coord g)) =
      (l.Bf⁻¹ * mg (Int.castRingHom _) (S.splitW g))⁻¹ := by
  rw [Scope.Bf_v X hl, map_coord, map_mul, mul_inv_rev, inv_inv, ←map_inv, ←map_inv]
  congr 1
  ext i j
  exact map_intCast X.fr _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten

