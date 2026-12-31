module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Script.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Coil

/-!
# Play preheating and normal comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Digit Rates

variable {T : MeterTree} {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]

namespace Script

open Matrix

variable (S : Script T p V)

def pools : Finset T.Pool := Finset.univ.filter (T.level · ≤ S.L)

@[simp] lemma mem_pools (q) : q ∈ S.pools ↔ T.level q ≤ S.L := by simp [pools]

def nfee (q : T.Pool) := S.D.2 q * S.b.normalDelta q + S.s * S.b.normalLoss q

def t₀ (q : T.Pool) := if T.level q ≤ S.L then preheat S.D q else 0

def w₀ (q : T.Pool) := if T.level q ≤ S.L then S.D.2 q + need S.R q else 1

def start (i : T.Row) : Tile p V :=
  ⟨startTemp S.D i, S.Y i, need S.R i.1⟩

def ntiles (A : Finset T.Pool) (i : T.Row) : Tile p V :=
  if i.1 ∈ A then S.start i else ⟨S.t₀ i.1, S.X i, S.w₀ i.1⟩

def coat (A : Finset T.Pool) : Matrix T.Row T.Row ℚ := Matrix.of fun i j =>
  (if i = j then 1 else 0) +
    if i.2.val ∧ j = (i.1, T.left) ∧ i.1 ∈ A then S.C.normal i.1 else 0

lemma coat_pools : S.coat S.pools = Matrix.of (Coat (S.C.top S.L)) := by
  ext i j
  simp [coat, Coat, Coil.top, ite_and]

lemma coat_single (A) (h : T.pair = false) : S.coat A = 1 := by
  ext ⟨q, l⟩ j
  rw [lane_eq h l]
  simp [coat, one_apply]

lemma coat_insert {A q} (h : T.pair = true) (hq : q ∉ A) :
    S.coat (insert q A) =
      transvection (q, T.right h) (q, T.left) (S.C.normal q) * S.coat A := by
  ext i j
  by_cases hi : i = (q, T.right h)
  · rw [hi, transvection_mul_apply_same]
    simp [coat, hq, eq_comm (a := j)]
  rw [transvection_mul_apply_of_ne _ _ _ _ hi]
  obtain ⟨q', l⟩ := i
  rcases lane_cases l with rfl|⟨_, rfl⟩
  · simp [coat]
  · have : q' ≠ q := fun he => hi (by rw [he])
    simp [coat, this]

def NReached (A : Finset T.Pool) := S.Reach (S.ntiles A) (S.coat A) (∑ q ∈ A, S.nfee q)

lemma nReached_empty : S.NReached ∅ := by
  have hm : S.coat ∅ = 1 := by ext; simp [coat, one_apply]
  simp only [NReached, hm, Finset.sum_empty]
  apply preheated
  · intro i
    unfold t₀
    split
    · exact S.fit.warm.preheat_nonneg _ ‹_›
    · exact le_rfl
  · intro i
    unfold w₀
    split
    · exact add_pos_of_nonneg_of_pos (S.fit.normal _).1 (S.fit.need_pos _ ‹_›)
    · exact zero_lt_one

lemma nReached_single (h : T.pair = false) : S.NReached S.pools := by
  have hf : ∑ q ∈ S.pools, S.nfee q = 0 := Finset.sum_eq_zero fun q hq => by
    obtain ⟨_, h1, h2⟩ := S.rows.single h q (by simpa using hq)
    simp [nfee, h1, h2]
  rw [NReached, coat_single _ _ h, hf]
  have h₀ := S.nReached_empty
  rw [NReached, coat_single _ _ h, Finset.sum_empty] at h₀
  apply h₀.weaken
  rintro ⟨q, l⟩
  rw [lane_eq h l]
  by_cases hq : T.level q ≤ S.L
  · simp [ntiles, hq, start, t₀, w₀, startTemp, spark]
    exact ⟨rfl, le_add_of_nonneg_left (S.fit.normal _).1, (S.rows.single h q hq).1 _⟩
  · simp [ntiles, hq]
    exact .refl ..

lemma nReached_insert (h : T.pair = true) {A q} (hA : S.NReached A)
    (hq : q ∉ A) (hl : T.level q ≤ S.L) :
    S.NReached (insert q A) := by
  rw [NReached, Finset.sum_insert hq, add_comm, coat_insert _ h hq]
  have ne : (q, T.left) ≠ (q, T.right h) := fun he =>
    Bool.false_ne_true (congrArg (fun z => z.2.val) he)
  unfold NReached at hA
  refine hA.normal ne ?_ (S.fit.need_pos _ hl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [ntiles, hq, start] using S.rows.paired h q hl
  all_goals try solve | simp [ntiles, hq, start, t₀, w₀, hl, startTemp, spark]
  rintro ⟨q', l⟩ h1 h2
  have : q' ≠ q := by
    rintro rfl
    rcases lane_cases l with rfl|⟨_, rfl⟩
    · exact h1 rfl
    · exact h2 rfl
  simp [ntiles, this]

lemma nReached : S.NReached S.pools := by
  cases h : T.pair
  · exact S.nReached_single h
  suffices ∀ A, A ⊆ S.pools → S.NReached A by exact this _ le_rfl
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => S.nReached_empty
  | insert q A hq ih =>
    rw [Finset.insert_subset_iff, mem_pools]
    exact fun ha => S.nReached_insert h (ih ha.2) hq ha.1

end Script
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
