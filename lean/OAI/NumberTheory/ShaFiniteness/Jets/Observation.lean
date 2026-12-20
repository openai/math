module

public import OAI.NumberTheory.ShaFiniteness.Jets.Based
public import OAI.NumberTheory.ShaFiniteness.Jets.ArchKit
public import OAI.NumberTheory.ShaFiniteness.Jets.Thin

/-! # Arrays of jets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet
open scoped Matrix

variable {E : Geo} {P Q : Pt} {d j k : ℕ} {f g : FF E} {R : Type*} [CommRing R]

abbrev Block (d j : ℕ) (R : Type*) := Matrix (Coord d j) (Coord d j) R

lemma card_coord [NeZero d] : Fintype.card (Coord d j) = j * d^2 := by
  simp [Coord, Grid.card, mul_comm]

open Classical

def RegularGrid (d : ℕ) (P : Pt) (f : FF E) := ∀ t : Grid d, f.Reg (P + t.val)

def UnitGrid (d : ℕ) (P : Pt) (f : FF E) := ∀ t : Grid d, f.Jump (P + t.val) 0

lemma UnitGrid.regular (h : UnitGrid d P f) : RegularGrid d P f := fun t => (h t).reg

lemma UnitGrid.ne (h : UnitGrid d P f) : f ≠ 0 := (h 0).ne

lemma UnitGrid.inv (h : UnitGrid d P f) : UnitGrid d P f⁻¹ := fun t => (h t).inv

lemma RegularGrid.add (hf : RegularGrid d P f) (hg : RegularGrid d P g) :
    RegularGrid d P (f+g) := fun t => (hf t).add (hg t)

lemma RegularGrid.mul (hf : RegularGrid d P f) (hg : RegularGrid d P g) :
    RegularGrid d P (f*g) := fun t => (hf t).times (hg t)

lemma RegularGrid.shift (hf : RegularGrid d P f) (t : Grid d) :
    (shift t.val f).Reg P := (reg_shift ..).mpr (hf t)

namespace Read

variable [Algebra ℂ R] (A : Read E P R)

/-- Observations in arrays: grid point × jet coefficient. -/
def obs (d j : ℕ) (f : FF E) (i : Coord d j) : R :=
  cf i.2 ((A.move j).get (shift i.1.val f))

lemma obs_add (hf : RegularGrid d P f) (hg : RegularGrid d P g) :
    A.obs d j (f+g) = A.obs d j f + A.obs d j g := by
  ext; rw [obs, map_add, Read.add _ (hf.shift _) (hg.shift _), map_add]; rfl

lemma obs_smul (hf : RegularGrid d P f) (c : ℂ) :
    A.obs d j (c • f) = c • A.obs d j f := by
  ext; rw [obs, map_smul, Read.smul _ (hf.shift _), cf_smul]; rfl

lemma obs_atPoint (f) :
    (A.atPoint Q).obs d j f = A.obs d j (shift (Q-P) f) := by
  ext; rw [obs, move_atPoint, atPoint_get, obs, shift_shift, shift_shift, add_comm (Q-P)]

lemma move_here : (here E P).move j = taylorAt E j P := by
  apply Read.ext
  intro f hf
  ext; rw [cf_move _ hf, here_get, moving_eval _ hf]

lemma obs_here (f : FF E) (i) :
    (here E P).obs d j f i = cf i.2 ((taylorAt E j (P+i.1.val)).get f) := by
  rw [obs, move_here, taylor_shift]

lemma obs_constant (f : FF E) :
    (constantAt E P R).obs d j f = algebraMap ℂ R ∘ (here E P).obs d j f := by
  ext; rw [obs, move_constantAt, cf_extend, Function.comp_apply, obs, move_here]

end Read

section

variable {ι κ S : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Ring S]

/-- Act separately per first index. -/
@[no_expose] def separate :
    (ι → Matrix κ κ S) →+* Matrix (ι × κ) (ι × κ) S :=
  (Matrix.reindexRingEquiv S (Equiv.prodComm _ _)).toRingHom.comp
    (Matrix.blockDiagonalRingHom _ _ _)

lemma separate_apply (M : ι → Matrix κ κ S) (x y) :
    separate M x y = if x.1 = y.1 then M x.1 x.2 y.2 else 0 := by rfl

lemma separate_vec (M : ι → Matrix κ κ S) (v) (x) :
    (separate M *ᵥ v) x = ∑ i, M x.1 x.2 i * v (x.1,i) := by
  simp [Matrix.mulVec, dotProduct, separate_apply, Fintype.sum_prod_type,
    ite_mul]

lemma separate_mul (M : ι → Matrix κ κ S) (N : Matrix (ι × κ) (ι × κ) S) (x y) :
    (separate M * N) x y = ∑ i, M x.1 x.2 i * N (x.1,i) y :=
  separate_vec M (fun z => N z y) x

lemma mul_separate (M : ι → Matrix κ κ S) (N : Matrix (ι × κ) (ι × κ) S) (x y) :
    (N * separate M) x y = ∑ i, N x (y.1,i) * M y.1 i y.2 := by
  simp [Matrix.mul_apply, separate_apply, Fintype.sum_prod_type,
    mul_ite]

end

namespace Read

variable [Algebra ℂ R] (A : Read E P R)

/-- Multiply by a rational function at the observations. -/
def mult (d j : ℕ) [NeZero d] (f : FF E) : Block d j R :=
  separate (fun t => regular ((A.move j).get (shift t.val f)))

variable [NeZero d]

lemma mult_apply (f) (x y : Coord d j) :
    A.mult d j f x y =
      if x.1 = y.1 ∧ y.2 ≤ x.2 then A.obs d j f (x.1,diff x.2 y.2) else 0 := by
  rw [mult, separate_apply, regular_apply, cf_mul_ind_pow]
  simp only [← Fin.le_def, ← ite_and, obs]

lemma mult_mul (hf : RegularGrid d P f) (hg : RegularGrid d P g) :
    A.mult d j (f*g) = A.mult d j f * A.mult d j g := by
  unfold mult
  rw [← map_mul]
  congr 1
  funext t
  rw [map_mul, Read.mul _ (hf.shift _) (hg.shift _), map_mul]; rfl

@[simp] lemma mult_one : A.mult d j 1 = 1 := by
  unfold mult
  rw [← map_one separate]
  congr 1; ext; simp

lemma mult_unit (hf : UnitGrid d P f) : IsUnit (A.mult d j f) := by
  refine ⟨⟨A.mult d j f, A.mult d j f⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← A.mult_mul hf.regular hf.inv.regular, mul_inv_cancel₀ hf.ne, mult_one]
  · rw [← A.mult_mul hf.inv.regular hf.regular, inv_mul_cancel₀ hf.ne, mult_one]

lemma obs_mul (hf : RegularGrid d P f) (hg : RegularGrid d P g) :
    A.obs d j (f*g) = A.mult d j f *ᵥ A.obs d j g := by
  ext
  rw [obs, map_mul, Read.mul _ (hf.shift _) (hg.shift _), mult, separate_vec, cf_mul]
  simp only [regular_apply, obs]

end Read

end OAI.NumberTheory.ShaFiniteness.Jets
