module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Combining padded widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

variable {s : Station I} {x w : Qty} {y z : I → Qty}

lemma Near.enlarge_sum (a : Near s y x) (b : Near s z w) (pad : 0 ≤ s.pad) :
    ∃ v, x+w ≤ v ∧ Near s (y+z) v := by
  classical
  have sp := a.supports.add b.supports
  have su : ∀ᶠ i in s.U.f, s.F.supports ((y+z) i) := by
    filter_upwards [a.current,b.current] with i u v
    exact u.add v
  let big (c : Col) := ∀ᶠ i in s.U.f, (x+w) c + s.pad ≤ (y+z) i c
  let v (c : Col) := if big c then (x+w) c + s.pad else (x+w) c
  have lo : x+w ≤ v := by
    intro c
    unfold v
    split
    · exact le_add_of_nonneg_right pad
    · exact le_rfl
  have le (c : Col) : ∀ᶠ i in s.U.f, v c ≤ (y+z) i c := by
    unfold v
    by_cases h : big c
    · simp only [ite_eq_left h]
      exact h
    · simp only [ite_eq_right h]
      filter_upwards [a.le,b.le] with i u z
      exact add_le_add (u c) (z c)
  have sv : s.F.supports v := by
    intro c hc
    obtain ⟨i,u,z⟩ := (su.and (le c)).exists
    rw [u c hc] at z
    exact le_antisymm z ((sp c hc).symm.trans_le (lo c))
  refine ⟨v,lo,sv,su,?_,?_⟩
  · filter_upwards [su, eventually_all.mpr (fun c : s.F => le c)] with i u z c
    by_cases h : c ∈ s.F
    · exact z ⟨c,h⟩
    · rw [sv c h,u c h]
  · intro c e p
    unfold v
    by_cases h : big c
    · simp only [ite_eq_left h, Pi.add_apply]
      filter_upwards [a.upper c _ (half_pos p),b.upper c _ (half_pos p)] with i u z
      linarith
    · simp only [ite_eq_right h]
      have : ∀ᶠ i in s.U.f, ¬ (x+w) c + s.pad ≤ (y+z) i c :=
        Ultrafilter.eventually_not.mpr h
      filter_upwards [this] with i u
      exact (not_le.mp u).le.trans (le_add_of_nonneg_right p.le)

variable {A B : I → Tokens} {m k : I → Marker}

lemma OrdMark.double_union (a : OrdMark s x A m) (b : OrdMark s w B k)
    (pad : 0 ≤ s.pad) (j : JoinTrim s) (f : Fits s A m B) :
    ∃ v, x+w ≤ v ∧ OrdMark s v (fun i => A i ∪ B i) m := by
  obtain ⟨v,r,h⟩ := a.width.enlarge_sum b.width pad
  have l : x ≤ v := (show x ≤ x+w from
    fun c => le_add_of_nonneg_right (b.white.nonneg c)).trans r
  refine ⟨v,r,⟨⟨⟨h.supports,a.white.nonneg.trans l,?_⟩,
    h.alter (f.disj.mono fun _ e => (Tokens.width_union e).symm),
    a.allowed.union b.allowed,?_,a.gate,j _ _ a.trim b.trim⟩,?_⟩⟩
  · intro i hi
    obtain ⟨k,hk⟩ := a.white.positive i hi
    exact ⟨k,hk.trans_le (l _)⟩
  · filter_upwards [a.marked,f.before] with i u z
    exact ⟨u.1.union z,u.2⟩
  · filter_upwards [a.plain,b.plain] with i u z
    exact u.union z

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
