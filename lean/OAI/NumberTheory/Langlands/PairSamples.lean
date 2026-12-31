module

public import OAI.NumberTheory.Langlands.Price.IntegralRead
public import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Zeroth cohomology observed in all degrees
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory LatticeModifications.Pair

variable {D : TriCat.{0}} {X : D} {P : Price D}

namespace Price

theorem J_eq_mass_iff (P : Price D) (j : ℤ) : P.J j X = P.mass X ↔ P.Low (-j) X := by
  rw [(P.cut _ X).low_iff, ← P.mass_eq_zero_iff, P.mass_upper, sub_eq_zero, J, eq_comm]

theorem J_shift_add (P : Price D) (X : D) (j : ℤ) :
    ∀ k : ℤ, P.J k (D.shift X j) = P.J (j+k) X := by
  refine TriCat.shift_ind (p := fun j => ∀ k : ℤ, P.J k (D.shift X j) = P.J (j+k) X)
    (by simp [D.shift_zero]) ?_ j
  intro i
  constructor
  · intro h k
    rw [P.J_susp (D.susp_shift _ _), h, show i + (k + 1) = i + 1 + k by omega]
  · intro h k
    have := h (k-1)
    rw [P.J_susp (D.susp_shift _ _), show i + 1 + (k - 1) = i + k by omega,
      sub_add_cancel] at this
    exact this

theorem J_left (P : Price D) (X : D) (t : ℤ) : ∃ j ≤ t, P.J j X = P.mass X :=
  let ⟨_, b, _, h⟩ := P.bounded X
  let ⟨j, le⟩ := exists_int_lt (min (t:ℝ) (-b))
  ⟨j, by exact_mod_cast (le_min_iff.mp le.le).1, (P.J_eq_mass_iff j).mpr
    (P.low_mono h (le_neg.mpr (le_min_iff.mp le.le).2))⟩

theorem J_right (P : Price D) (X : D) (t : ℤ) : ∃ j ≥ t, P.J j X = 0 :=
  let ⟨a, _, h, _⟩ := P.bounded X
  let ⟨j, le⟩ := exists_int_gt (max (t:ℝ) (-a))
  ⟨j, by exact_mod_cast (max_le_iff.mp le.le).1, P.J_eq_zero_iff.mpr
    (P.high_mono h (neg_le.mpr (max_le_iff.mp le.le).2))⟩

namespace Zeroth

variable {E : Ac.{0}} [Abel E] [Measured E] {H : AF D.ac E} (h : P.Zeroth H)
include h

theorem length_obs (X : D) (j : ℤ) : len E (obs H X j) = P.J j X - P.J (j+1) X := by
  have e := h.J_zero (D.shift X j)
  rw [P.J_shift_add, add_zero, P.J_shift_add] at e
  exact (sub_eq_iff_eq_add.mpr e).symm

theorem sum_length_obs (X : D) {j k : ℤ} (le : j ≤ k) :
    ∑ i ∈ Finset.Ico j k, len E (obs H X i) = P.J j X - P.J k X := by
  induction k, le using Int.leInduction with
  | base => simp
  | succ k le ih =>
    have e : Finset.Ico j (k+1) = insert k (Finset.Ico j k) := by
      ext; simp; omega
    rw [e, Finset.sum_insert (by simp), ih, h.length_obs]
    ring

theorem high_iff_zero {p : ℝ} :
    P.High p X ↔ ∀ j : ℤ, -(j:ℝ) ≤ p → IsZeroA (obs H X j) := by
  constructor
  · intro high j hj
    have hj' : -((j+1 : ℤ):ℝ) ≤ p := by push_cast; linarith
    rw [← (len_faithful E).eq_zero, h.length_obs,
      P.J_eq_zero_iff.mpr (P.high_mono high hj), P.J_eq_zero_iff.mpr (P.high_mono high hj'),
      sub_self]
  · intro z
    let j := -⌊p⌋
    have hj : -(j:ℝ) = ↑⌊p⌋ := by simp [j]
    obtain ⟨k,le,hk⟩ := P.J_right X j
    rw [h.integral.high_floor, ← hj, ← P.J_eq_zero_iff, ← hk, ← sub_eq_zero,
      ← h.sum_length_obs X le]
    refine Finset.sum_eq_zero fun i hi => (len_faithful E).eq_zero.mpr (z i ?_)
    calc
      _ ≤ -(j:ℝ) := neg_le_neg (Int.cast_le.mpr (Finset.mem_Ico.mp hi).1)
      _ ≤ _ := hj.trans_le (Int.floor_le _)

theorem ge_iff_above {p : ℝ} : P.Ge p X ↔ Above H p X :=
  ⟨fun high _ hj => h.high_iff_zero.mp (high hj) _ le_rfl,
    fun a _ hp => h.high_iff_zero.mpr fun i hi => a i (hi.trans_lt hp)⟩

theorem low_iff_below {p : ℝ} : P.Low p X ↔ Below H p X := by
  constructor
  · intro low j hj
    have f : ⌊p⌋ < -j := by exact_mod_cast (Int.floor_le p).trans_lt hj
    have jk : (⌊p⌋:ℝ) ≤ -((j+1 : ℤ):ℝ) := by exact_mod_cast show ⌊p⌋ ≤ -(j+1) by omega
    rw [← (len_faithful E).eq_zero, h.length_obs,
      (P.J_eq_mass_iff _).mpr (P.low_mono low hj.le),
      (P.J_eq_mass_iff _).mpr (P.low_mono (h.integral.low_floor.mp low) jk), sub_self]
  · intro z
    let k := -⌊p⌋
    have hk : -(k:ℝ) = ↑⌊p⌋ := by simp [k]
    obtain ⟨j,le,hj⟩ := P.J_left X k
    rw [h.integral.low_floor, ← hk, ← P.J_eq_mass_iff, ← hj, eq_comm, ← sub_eq_zero,
      ← h.sum_length_obs X le]
    refine Finset.sum_eq_zero fun i hi => (len_faithful E).eq_zero.mpr (z i ?_)
    have := (Finset.mem_Ico.mp hi).2
    exact (Int.lt_floor_add_one p).trans_le (by exact_mod_cast show ⌊p⌋+1 ≤ -i by omega)

end Zeroth
end Price

namespace LatticeModifications.Pair

@[expose] def Counts (f : ℤ → ℝ) (x : ℝ) : Prop :=
  (Function.support f).Finite ∧ (∑ᶠ i, f i) = x

theorem Counts.add {f g : ℤ → ℝ} {x y} (hf : Counts f x) (hg : Counts g y) :
    Counts (fun i => f i + g i) (x+y) :=
  ⟨(hf.1.union hg.1).subset (Function.support_add ..),
    by rw [finsum_add_distrib hf.1 hg.1, hf.2, hg.2]⟩

theorem Counts.finsum {ι : Type} [Finite ι] {f : ι → ℤ → ℝ} {x : ι → ℝ}
    (h : ∀ i, Counts (f i) (x i)) : Counts (fun j => ∑ᶠ i, f i j) (∑ᶠ i, x i) := by
  classical
  let := Fintype.ofFinite ι
  simp_rw [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [Counts]
  | insert i _ hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

end LatticeModifications.Pair

namespace Price.Zeroth

variable {E : Ac.{0}} [Abel E] [Measured E] {H : AF D.ac E} (h : P.Zeroth H)
include h

theorem counts (X : D) : Counts (fun i => len E (obs H X i)) (P.mass X) := by
  obtain ⟨j,-,hj⟩ := P.J_left X 0
  obtain ⟨k,le,hk⟩ := P.J_right X j
  have s : Function.support (fun i => len E (obs H X i)) ⊆ ↑(Finset.Ico j k) := by
    intro i hi
    apply Finset.mem_Ico.mpr

    constructor
    · by_contra! e
      exact hi ((len_faithful E).eq_zero.mpr
        (h.low_iff_below.mp ((P.J_eq_mass_iff _).mp hj) _ (by exact_mod_cast neg_lt_neg e)))
    · by_contra! e
      exact hi ((len_faithful E).eq_zero.mpr
        (h.high_iff_zero.mp (P.J_eq_zero_iff.mp hk) _ (by exact_mod_cast neg_le_neg e)))
  refine ⟨(Finset.finite_toSet _).subset s, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ s, h.sum_length_obs X le, hj, hk, sub_zero]

variable {C : TriCat.{0}} {F : C ⥤ D} (t : TriCat.Exact F)

omit h [Abel E] [Measured E] in
noncomputable def obsPre (t : TriCat.Exact F) (H : AF D.ac E) (X : C) (i : ℤ) :
    IsoA (obs (t.af.seq H) X i) (obs H (F.obj X) i) :=
  H.sampleIso (t.shift X i).some

theorem counts_pre (X : C) :
    Counts (fun i => len E (obs (t.af.seq H) X i)) (P.mass (F.obj X)) := by
  simp_rw [(len E).iso (obsPre t H X _)]
  exact h.counts _

theorem ge_pre {p} {X} : Above (t.af.seq H) p X ↔ P.Ge p (F.obj X) := by
  rw [h.ge_iff_above]
  exact ⟨fun z i hi => (z i hi).of_iso (obsPre t H X i).symm,
    fun z i hi => (z i hi).of_iso (obsPre t H X i)⟩

theorem low_pre {p} {X} : Below (t.af.seq H) p X ↔ P.Low p (F.obj X) := by
  rw [h.low_iff_below]
  exact ⟨fun z i hi => (z i hi).of_iso (obsPre t H X i).symm,
    fun z i hi => (z i hi).of_iso (obsPre t H X i)⟩

end Price.Zeroth
end OAI.NumberTheory.Langlands
