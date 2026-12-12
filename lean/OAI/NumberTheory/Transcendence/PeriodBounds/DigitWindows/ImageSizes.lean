module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates
import OAI.NumberTheory.Transcendence.Modularity.LLC.CCol

/-!
# Image sizes

For integral wire gates and p-adic gates on columns of a digit band:
the index of the image divides that on the original lattice. In the integral square case, in particular,
sharp kernel and image bounds in terms of the p-adic valuation of
the determinant. These are divisibility results, giving inequalities of
course in the nonzero cases.

Reuses lattice-index formula as packaged in
`OAI.NumberTheory.Transcendence.Modularity.LLC.C.Col`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open Function Matrix

variable [Digit] {I J : Type} [Fintype I]
local notation "p" => Digit.val

lemma op_index (K : Region) {R : Type*} [CommRing R]
    (f : R →+* Word K) (M : Matrix J I R) :
    (op (M.map f)).range.index ∣ M.mulVecLin.range.toAddSubgroup.index := by
  let g : (J → R) →+ (J → Word K) :=
    { toFun := fun x => f ∘ x
      map_zero' := funext fun _ => map_zero f
      map_add' := fun _ _ => funext fun _ => map_add f .. }
  have s : Surjective g := by
    intro y
    choose x hx using fun j => ZMod.ringHom_surjective f (y j)
    exact ⟨x, funext hx⟩
  rw [← AddSubgroup.index_comap_of_surjective _ s]
  apply AddSubgroup.index_dvd_of_le
  rintro _ ⟨x, rfl⟩
  refine ⟨f ∘ x, ?_⟩
  rw [op_apply]
  exact (funext (f.map_mulVec M x)).symm

lemma opP_index (K : Region) (M : Matrix J I ℤ_[p]) :
    (opP K M).range.index ∣ M.mulVecLin.range.toAddSubgroup.index := by
  rw [opP_eq]
  exact op_index ..

lemma cop_index {K : Region} (M : Matrix J I (Word K)) :
    (cop M).range.index = (op M).range.index ^ 2 := by
  have c (x : CTag I K) (j : J) (b : Bool) :
      cop M x (j,b) = op M (fun i => x (i,b)) j := by
    rw [cop, op_apply, op_apply, ← mv_eq_mulVec, ← mv_eq_mulVec]
    exact mv_dbl ..
  let f : CTag J K →+ (Bool → J → Word K) :=
    { toFun := fun x b j => x (j,b)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have s : Surjective f := fun x => ⟨(fun r => x r.2 r.1), rfl⟩
  have : (cop M).range =
      AddSubgroup.comap f (AddSubgroup.pi Set.univ (fun _ => (op M).range)) := by
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_pi]
    constructor
    · rintro ⟨x, rfl⟩ b -
      exact ⟨_, funext fun j => (c x j b).symm⟩
    · intro h
      choose x hx using fun b => h b (Set.mem_univ _)
      refine ⟨fun r => x r.2 r.1, funext ?_⟩
      rintro ⟨j,b⟩
      rw [c]
      exact congrFun (hx b) j
  rw [this, AddSubgroup.index_comap_of_surjective _ s, AddSubgroup.index_pi]
  simp [pow_two]

lemma copP_index (K : Region) (M : Matrix J I ℤ_[p]) :
    (copP K M).range.index ∣ M.mulVecLin.range.toAddSubgroup.index ^ 2 := by
  rw [copP_eq, cop_index]
  exact pow_dvd_pow_of_dvd (opP_index K M) _

variable [DecidableEq I]

lemma opZ_det (K : Region) (M : Matrix I I ℤ) (h : M.det ≠ 0) :
    (opZ K M).range.index ∣ M.det.natAbs :=
  (op_index K (Int.castRingHom _) M).trans (Modularity.LLC.index_colSpan_int M h).dvd

lemma opZ_ker (K : Region) (M : Matrix I I ℤ) (h : M.det ≠ 0) :
    Nat.card (opZ K M).ker ≤ M.det.natAbs := by
  rw [← AddSubgroup.index_range]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h) (opZ_det K M h)

lemma opZ_part (K : Region) (M : Matrix I I ℤ) (h : M.det ≠ 0) :
    (opZ K M).range.index ∣ p ^ padicValNat p M.det.natAbs := by
  have d := (opZ K M).range.index_dvd_card
  rw [Nat.card_fun, show Nat.card (Word K) = p ^ K.len from Nat.card_zmod _, ← pow_mul] at d
  obtain ⟨a, -, e⟩ := (Nat.dvd_prime_pow Digit.prime).mp d
  rw [e]
  apply pow_dvd_pow
  rw [← Nat.pow_dvd_iff_le_padicValNat Digit.prime.ne_one (Int.natAbs_pos.mpr h).ne', ← e]
  exact opZ_det K M h

lemma opZ_exists (K : Region) (M : Matrix I I ℤ) (h : M.det ≠ 0)
    {b : ℕ} (hb : padicValNat p M.det.natAbs ≤ b) (y : I → Word K) :
    ∃ x, opZ K M x = (p ^ b) • y := by
  obtain ⟨z, e⟩ := (opZ_part K M h).trans (pow_dvd_pow _ hb)
  rw [e, mul_smul]
  exact (opZ K M).range.nsmul_index_mem (z • y)

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
