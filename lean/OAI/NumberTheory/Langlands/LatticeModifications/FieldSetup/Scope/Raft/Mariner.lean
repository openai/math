module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Regatta

/-!
# Connecting rafts to masts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open MGL Tags.String Gale Wall
open Rig (mark Majorant Separated sun Ledger Writable Ball)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : l.Raft} {z : S.Timbre p}

local notation "Label" => AutoSpace S.n F

def mast (a : l.Raft) : l.Mast := ⟨a.shape, a.side, a.neutral⟩

lemma mast_surjective : Function.Surjective (mast (l := l)) := by
  rintro ⟨q, s, h⟩
  obtain ⟨b, rfl, rfl⟩ := Cut.build l q s h
  exact ⟨b, rfl⟩

lemma lee_of_dormant {e} (d : a.profile.Dormant l.perm e) : a.Lee e := by
  rintro r h
  obtain ⟨i, hi⟩ := l.above_eq_iff.mp h.symm
  have mem : a.shape.step r ∈ a.profile.word := by
    obtain ⟨j, rfl⟩ := a.arr.legEquiv.surjective r
    simpa only [a.arr.word_get] using a.profile.word.get_mem j
  exact d _ mem i hi

variable {x : a.String z} {N : ℕ}

lemma moored_spirit (h : a.Moored N x) : x.spirit = (a.root z).spirit := by
  unfold spirit mood
  rw [root_red, h.degree]
  congr 1
  funext e
  split
  · rename_i d
    -- The two APIs for absolute factors of cosets (`pier`
    -- and `portion`) use the same construction argumentwise.
    exact congrArg some (h.lee e (lee_of_dormant d))
  · rfl

lemma root_moored (h : a.Hull N) : a.Moored N (a.root z) := a.moored h rfl

lemma sailing_room (z : S.Timbre p) (r T : ℝ) (hr : 0 < r) (pos : 0 < T) :
    ∃ h > 0, h ≤ T ∧ S.octaveWind p * h ≤ r ∧ Clear z (S.octaveWind p * h) := by
  obtain ⟨s, hs, clear⟩ := TagSynch.residual z
  let h := min T (min r s / S.octaveWind p)
  have d := S.octaveWind_pos p
  have room : S.octaveWind p * h ≤ min r s := by
    rw [mul_comm, ←le_div_iff₀ d]
    exact min_le_right ..
  exact ⟨h, by positivity, min_le_left .., (le_min_iff.mp room).1, clear.mono (le_min_iff.mp room).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
