module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
import Mathlib.Tactic.Linarith

/-!
# Degree lattice with linear binding conditions

Abstract setting for constructing a tropical functional. `L` is a lattice
with modular degree; elements of `R` are operators. Units act on the
lattice and shift degree uniformly. The condition xA≤B on operators x
is linear, and compatible with this action for units.

Systems X also act: XA is the join of uA over units u of X.
This makes sense by the many units condition.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

public structure LatticeData (k R : Type) (L : Type*)
    [Field k] [CommRing R] [Algebra k R] [Lattice L] where
  deg : L → ℝ
  perm : Rˣ → L ≃o L
  binds : L → L → Submodule k R
  manyUnits : ManyUnits k R
  mono : Monotone deg
  modular (A B) : deg (A ⊓ B) + deg (A ⊔ B) = deg A + deg B
  perm_mul (u v A) : perm (u * v) A = perm u (perm v A)
  shift (u A B) : deg (perm u A) - deg (perm u B) = deg A - deg B
  unit_binds (u : Rˣ) (A B) : (u : R) ∈ binds A B ↔ perm u A ≤ B

namespace LatticeData

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} {L : Type*} [Field k] [CommRing R] [Algebra k R] [Lattice L]
variable (w : LatticeData k R L)


lemma exists_act (X : System k R) (A : L) :
    ∃ C, ∀ B, C ≤ B ↔ X.sub ≤ w.binds A B := by
  obtain ⟨d, u, hu⟩ := w.manyUnits.exists_fin_units X
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => w.perm (u i) A), fun B => ?_⟩
  rw [Finset.sup'_le_iff, ← hu, Submodule.span_le, Set.range_subset_iff]
  simp [w.unit_binds]

public section

def act (X : System k R) (A : L) : L := (w.exists_act X A).choose

lemma act_le (X : System k R) (A B : L) :
    w.act X A ≤ B ↔ X.sub ≤ w.binds A B :=
  (w.exists_act X A).choose_spec B

lemma act_binds (X : System k R) (A : L) : X.sub ≤ w.binds A (w.act X A) :=
  (w.act_le ..).mp le_rfl

lemma act_le_units (X : System k R) (A B : L) :
    w.act X A ≤ B ↔ ∀ u : Rˣ, (u : R) ∈ X.sub → w.perm u A ≤ B := by
  simp_rw [act_le, ← w.unit_binds]
  refine ⟨fun h _ hu => h hu, fun h => ?_⟩
  obtain ⟨d, u, hu⟩ := w.manyUnits.exists_fin_units X
  rw [← hu, Submodule.span_le, Set.range_subset_iff]
  exact fun i => h _ (by rw [← hu]; exact Submodule.subset_span (Set.mem_range_self _))

lemma act_mono (X : System k R) : Monotone (w.act X) := by
  intro A B h
  rw [act_le_units]
  exact fun u hu => ((w.perm u).monotone h).trans ((w.unit_binds ..).mp (w.act_binds X B hu))


lemma act_mono_system {X Y : System k R} (h : X ≤ Y) (A : L) :
    w.act X A ≤ w.act Y A :=
  (w.act_le ..).mpr (((le_def ..).mp h).trans (w.act_binds ..))

lemma act_sup (X : System k R) (A B : L) :
    w.act X (A ⊔ B) = w.act X A ⊔ w.act X B := by
  refine le_antisymm ((w.act_le_units ..).mpr fun u hu => ?_)
    (sup_le (w.act_mono _ le_sup_left) (w.act_mono _ le_sup_right))
  rw [map_sup]
  exact sup_le_sup ((w.unit_binds ..).mp (w.act_binds _ _ hu))
    ((w.unit_binds ..).mp (w.act_binds _ _ hu))

lemma sup_act (X Y : System k R) (A : L) :
    w.act (X ⊔ Y) A = w.act X A ⊔ w.act Y A :=
  eq_of_forall_ge_iff fun _ => by simp [act_le]

@[simp] lemma act_single (u : Rˣ) (A : L) :
    w.act (single k u) A = w.perm u A :=
  eq_of_forall_ge_iff fun _ => by
    rw [act_le, sub_single, Submodule.span_singleton_le_iff_mem, unit_binds]

@[simp] lemma perm_one (A : L) : w.perm 1 A = A := by
  apply (w.perm 1).injective
  rw [← perm_mul, mul_one]

@[simp] lemma act_one (A : L) : w.act 1 A = A := by
  rw [← single_one, act_single, perm_one]

lemma act_pencil (u : Rˣ) (A : L) :
    w.act (pencil k (u : R)) A = A ⊔ w.perm u A := by
  rw [pencil_unit, sup_act, act_one, act_single]


lemma act_le_gens {ι : Type*} {X : System k R} (u : ι → Rˣ)
    (h : Submodule.span k (Set.range fun i => (u i : R)) = X.sub) (A B : L) :
    w.act X A ≤ B ↔ ∀ i, w.perm (u i) A ≤ B := by
  rw [act_le, ← h, Submodule.span_le, Set.range_subset_iff]
  simp [unit_binds]

lemma act_mul (X Y : System k R) (A : L) :
    w.act (X * Y) A = w.act X (w.act Y A) := by
  obtain ⟨m, u, hu⟩ := w.manyUnits.exists_fin_units X
  obtain ⟨n, v, hv⟩ := w.manyUnits.exists_fin_units Y
  apply eq_of_forall_ge_iff
  intro B
  rw [w.act_le_gens (X := X) u hu]
  simp_rw [← OrderIso.le_symm_apply, w.act_le_gens (X := Y) v hv]
  rw [act_le, System.sub_mul, ← hu, ← hv, Submodule.span_mul_span, Submodule.span_le]
  constructor
  · intro h i j
    rw [OrderIso.le_symm_apply, ← perm_mul, ← unit_binds]
    exact h (Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j))
  · rintro h _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change ((u i * v j : Rˣ) : R) ∈ w.binds A B
    rw [unit_binds, perm_mul, ← OrderIso.le_symm_apply]
    exact h i j


lemma act_perm (X : System k R) (u : Rˣ) (A : L) :
    w.act X (w.perm u A) = w.perm u (w.act X A) := by
  rw [← act_single, ← act_mul, mul_comm, act_mul, act_single]

@[expose] def gain (X : System k R) (A : L) : ℝ :=
  w.deg (w.act X A) - w.deg A

@[expose] def low (X : System k R) : ℝ := ⨅ A, w.gain X A

@[simp] lemma gain_one (A : L) : w.gain 1 A = 0 := by rw [gain, act_one, sub_self]

lemma gain_mono {X Y : System k R} (h : X ≤ Y) (A : L) : w.gain X A ≤ w.gain Y A :=
  sub_le_sub_right (w.mono (w.act_mono_system h A)) _

lemma gain_mul (X Y : System k R) (A : L) :
    w.gain (X * Y) A = w.gain X (w.act Y A) + w.gain Y A := by
  unfold gain
  rw [act_mul]
  abel

lemma gain_perm (X : System k R) (u : Rˣ) (A : L) :
    w.gain X (w.perm u A) = w.gain X A := by
  rw [gain, act_perm, shift, gain]

lemma gain_single (u : Rˣ) (A B : L) :
    w.gain (single k u) A = w.gain (single k u) B := by
  simp only [gain, act_single]
  linarith [w.shift u A B]


lemma gain_lattice (X : System k R) (A B : L) :
    w.gain X (A ⊓ B) + w.gain X (A ⊔ B) ≤ w.gain X A + w.gain X B := by
  have h : w.act X (A ⊓ B) ≤ w.act X A ⊓ w.act X B :=
    le_inf (w.act_mono _ inf_le_left) (w.act_mono _ inf_le_right)
  unfold gain
  rw [act_sup]
  linarith [w.mono h, w.modular A B, w.modular (w.act X A) (w.act X B)]

lemma low_le (X : System k R) (A : L) : w.low X ≤ w.gain X A := by
  refine ciInf_le ?_ A
  obtain ⟨u, hu⟩ := w.manyUnits.exists_unit X
  refine ⟨w.gain (single k u) A, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact (w.gain_single u A B).le.trans (w.gain_mono ((X.single_le u).mpr hu) B)

lemma low_single (u : Rˣ) (A : L) : w.low (single k u) = w.gain (single k u) A := by
  have : Nonempty L := ⟨A⟩
  exact le_antisymm (w.low_le _ _) (le_ciInf fun B => (w.gain_single u A B).le)


variable [Nonempty L]

lemma le_low {X : System k R} {r : ℝ} (h : ∀ A, r ≤ w.gain X A) : r ≤ w.low X :=
  le_ciInf h

lemma low_mono : Monotone w.low :=
  fun _ _ h => w.le_low fun A => (w.low_le _ _).trans (w.gain_mono h A)

@[simp] lemma low_one : w.low 1 = 0 := by simp [low]

lemma le_low_mul (X Y : System k R) : w.low X + w.low Y ≤ w.low (X * Y) :=
  w.le_low fun _ => by rw [gain_mul]; exact add_le_add (w.low_le _ _) (w.low_le _ _)

lemma le_low_pow (X : System k R) (n : ℕ) : n • w.low X ≤ w.low (X ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (add_le_add_left ih _).trans (w.le_low_mul _ _)

lemma low_single_mul (u : Rˣ) (X : System k R) :
    w.low (single k u * X) = w.low (single k u) + w.low X := by
  refine le_antisymm ?_ (w.le_low_mul _ _)
  rw [← sub_le_iff_le_add']
  refine w.le_low fun A => ?_
  rw [sub_le_iff_le_add', w.low_single u (w.act X A), ← gain_mul]
  exact w.low_le _ _

end
end LatticeData
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop

