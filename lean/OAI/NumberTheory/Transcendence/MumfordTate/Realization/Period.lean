module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# Complex period matrix

`Frames.period` gives the Betti-to-de Rham comparison in coordinates.
Thus its **inverse** has columns the periods of the de Rham basis.
-/

@[expose] public section
noncomputable section

open Module Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell.Frames

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}
  {n : Type} (r : X.Frames s i n)

/-- The de Rham frame in complex cohomology. -/
def dc (j : n) := X.period s i (r.d j)

lemma formsBasis_bc [HBFinite] : FormsBasis ℂ r.bc :=
  ⟨r.bcBasis, funext r.bcBasis_apply⟩

lemma castB_repr (x : X.HB (Sp.pt s) ℚ i) [Fintype n] :
    X.castB _ _ ℚ ℂ x = ∑ j, (r.b.repr x j : ℂ) • r.bc j := by
  convert congrArg (X.castB _ _ ℚ ℂ) (r.b.sum_repr x).symm using 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, bc]
  exact IsScalarTower.algebraMap_smul ℂ (r.b.repr x j) (r.bc j)

lemma period_repr (x : X.HD i) [Fintype n] :
    X.period s i x = ∑ j, s (r.d.repr x j) • r.dc j := by
  convert congrArg (X.period s i) (r.d.sum_repr x).symm using 1
  rw [map_sum]
  simp [dc, map_smulₛₗ]

section
variable [Fintype n]

/-- Read complex Betti coordinates. -/
def B : (n → ℂ) →ₗ[ℂ] X.HB (Sp.pt s) ℂ i :=
  Fintype.linearCombination ℂ r.bc

/-- Read complex de Rham coordinates. -/
def D : (n → ℂ) →ₗ[ℂ] X.HB (Sp.pt s) ℂ i :=
  Fintype.linearCombination ℂ r.dc

lemma B_apply (v) : r.B v = ∑ j, v j • r.bc j := rfl

lemma D_apply (v) : r.D v = ∑ j, v j • r.dc j := rfl

lemma B_repr (x : X.HB (Sp.pt s) ℚ i) :
    r.B (fun j => (r.b.repr x j : ℂ)) = X.castB _ _ ℚ ℂ x :=
  (r.castB_repr _).symm

lemma D_repr (x : X.HD i) :
    r.D (fun j => s (r.d.repr x j)) = X.period s i x :=
  (r.period_repr _).symm

lemma B_eq [HBFinite] (v) : r.B v = r.bcBasis.equivFun.symm v := by
  simp [B_apply, Basis.equivFun_symm_apply, bcBasis_apply]

lemma bijective_B [HBFinite] : Function.Bijective r.B :=
  r.formsBasis_bc.bijective_linearCombination

variable [DecidableEq n]

lemma B_single (j : n) :
    r.B (Pi.single j 1) = r.bc j := by simp [B_apply, Pi.single_apply]

lemma D_single (j : n) :
    r.D (Pi.single j 1) = r.dc j := by simp [D_apply, Pi.single_apply]


/-- Complex period matrix, from Betti coordinates to de Rham coordinates. -/
def period : GL n ℂ := glBetween ℂ r.bc r.dc

attribute [irreducible] period

end

class PeriodBC : Prop where
  bc {k : Type} [Field k] (X : Cell (SchFT k)) (s : k →+* ℂ) (i : ℤ) :
    IsBC s (X.period s i)

variable [PeriodBC]

lemma formsBasis_dc : FormsBasis ℂ r.dc :=
  r.d.formsBasis.map_bc (PeriodBC.bc X s i)

def dcBasis : Basis n ℂ (X.HB (Sp.pt s) ℂ i) := r.formsBasis_dc.basis

lemma dcBasis_apply (j : n) : r.dcBasis j = r.dc j :=
  congrFun r.formsBasis_dc.coe_basis _

theorem Existence.assemblyStep [HBFinite] : Existence where
  fin {k} _ X s i := by
    let b := finBasis ℚ (X.HB (Sp.pt s) ℚ i)
    let d := Module.Free.chooseBasis k (X.HD i)
    let e := ((PeriodBC.bc X s i).basis d).indexEquiv (X.castBasis _ _ _ ℂ b)
    exact ⟨_, ⟨b, d.reindex e⟩⟩

variable [Fintype n]

lemma bijective_D : Function.Bijective r.D :=
  r.formsBasis_dc.bijective_linearCombination

lemma D_eq (v) : r.D v = r.dcBasis.equivFun.symm v := by
  simp [D_apply, Basis.equivFun_symm_apply, dcBasis_apply]

variable [DecidableEq n] [HBFinite]

lemma expresses_period : Expresses r.period.val r.bc r.dc := by
  rw [period]
  exact r.formsBasis_bc.expresses r.formsBasis_dc

lemma expresses_period_inv : Expresses (r.period⁻¹).val r.dc r.bc :=
  r.expresses_period.inv

lemma D_period (v) :
    r.D (r.period.val *ᵥ v) = r.B v :=
  (r.expresses_period.mulVec v).symm

lemma B_period_inv (v) :
    r.B ((r.period⁻¹).val *ᵥ v) = r.D v :=
  (r.expresses_period_inv.mulVec v).symm

lemma period_inv_mulVec_repr (x : X.HD i) :
    (r.period⁻¹).val *ᵥ (fun j => s (r.d.repr x j)) =
      r.bcBasis.equivFun (X.period s i x) := by
  apply r.bijective_B.injective
  rw [r.B_period_inv, r.D_repr, r.B_eq, LinearEquiv.symm_apply_apply]

lemma period_mulVec_repr (x : X.HB (Sp.pt s) ℚ i) :
    r.period.val *ᵥ (fun j => (r.b.repr x j : ℂ)) =
      r.dcBasis.equivFun (X.castB _ _ ℚ ℂ x) := by
  apply r.bijective_D.injective
  rw [r.D_period, r.B_repr, r.D_eq, LinearEquiv.symm_apply_apply]

lemma period_inv_val :
    (r.period⁻¹).val = r.bcBasis.toMatrix r.dc :=
  (Expresses.basis_iff _).mp (r.expresses_period_inv.congr_right fun j => (r.bcBasis_apply j).symm)

/-- Inverse period matrix entries are the periods of the de Rham basis,
read in the Betti basis. -/
lemma period_inv_apply (a j) :
    r.period⁻¹ a j = r.bcBasis.repr (X.period s i (r.d j)) a := by
  rw [r.period_inv_val]
  rfl

lemma period_d (j) :
    X.period s i (r.d j) = ∑ a, r.period⁻¹ a j • r.bc a :=
  r.expresses_period_inv.eq j

lemma period_val :
    r.period.val = r.dcBasis.toMatrix r.bc :=
  (Expresses.basis_iff _).mp (r.expresses_period.congr_right fun j => (r.dcBasis_apply j).symm)

lemma period_apply (a j) :
    r.period a j = r.dcBasis.repr (r.bc j) a := by
  rw [r.period_val]
  rfl

end OAI.NumberTheory.Transcendence.Cell.Frames
