module

public import OAI.NumberTheory.ShaFiniteness.Chi.Update
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# Tracking a grid charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

structure Track (F : T.Flow) (g : Levels) (N : Fin (g.n + 1) → T.Lat)
    (U : Fin g.n → T.Sub) : Prop where
  steady i : Steady F (N i)
  step (i : Fin g.n) : N i.succ = update F (N i.castSucc) (U i) (g.jump i)

namespace Track
variable {F : T.Flow} {g : Levels} {N : Fin (g.n + 1) → T.Lat}
    {U : Fin g.n → T.Sub} (h : Track F g N U)
include h

lemma shrink (j) : N j ≤ N 0 := by
  induction j using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    rw [h.step i]
    exact (update_le (h.steady _) (g.jump_pos i).le).trans ih

lemma weighted {A : T.Sub} (ha : F.Stable A) {t} (lo : g.lo ≤ t) (hi : t ≤ g.hi)
    (stay : ∀ i : Fin g.n, g i.succ ≤ t → A ≤ U i)
    (pay : ∀ i : Fin g.n, t < g i.succ → U i ≤ A) :
    ∃ d, g.hi - t ≤ d ∧ d ≤ g.hi - t + g.mesh ∧
      Weighted (N (Fin.last _)) A (F.shift d (N 0)) := by
  have aux (j) : ∃ d, g j - t ≤ d ∧ (g j ≤ t → d = 0) ∧
      (t ≤ g j → d ≤ g j - t + g.mesh) ∧ Weighted (N j) A (F.shift d (N 0)) := by
    induction j using Fin.induction with
    | zero =>
      refine ⟨0, sub_nonpos.mpr lo, fun _ => rfl, ?_, ?_⟩
      · intro; linarith [g.mesh_nonneg]
      · simpa using weighted_self (N 0) A
    | succ i ih =>
      obtain ⟨d,a,b,c,w⟩ := ih
      rw [h.step i]
      rcases le_or_gt (g i.succ) t with k|k
      · obtain rfl := b ((g.lt_succ i).le.trans k)
        refine ⟨0, sub_nonpos.mpr k, fun _ => rfl, ?_, ?_⟩
        · intro; linarith [g.mesh_nonneg]
        · exact w.stay (stay i k) (h.steady _) (g.jump_pos i).le
      refine ⟨g.jump i + d, by unfold Levels.jump; linarith,
        fun e => (k.not_ge e).elim, fun _ => ?_, ?_⟩
      · rcases le_total (g i.castSucc) t with l|l
        · rw [b l]; linarith [g.jump_le i]
        · unfold Levels.jump; linarith [c l]
      · rw [F.shift_add]; exact w.pay ha (pay i k) _
  obtain ⟨d,a,_,c,w⟩ := aux (Fin.last _)
  exact ⟨_,a,c hi,w⟩

end Track

theorem track {F : T.Flow} {g : Levels} {N : Fin (g.n + 1) → T.Lat}
    {U : Fin g.n → T.Sub} {ι : Type*} [Fintype ι] [Nonempty ι]
    (bp : ι → (T ⟶ₜ T)) (sum : ∀ x, ∑ s, bp s x = x)
    (start : ∀ s, Matches F (bp s) (N 0) (N 0))
    (next : ∀ s (i : Fin g.n), Matches F (bp s) (N i.castSucc) (N i.castSucc) →
      Matches F (bp s) (N i.succ) (update F (N i.castSucc) (U i) (g.jump i))) :
    Track F g N U := by
  have collapse {L K} (h : ∀ s, Matches F (bp s) L K) : L = K := by
    apply le_antisymm
    · intro x hx; rw [← sum x]; exact K.sg.sum_mem fun _ _ => (h _).sends hx
    · intro x hx; rw [← sum x]; exact L.sg.sum_mem fun _ _ => (h _).back hx
  have self (j) : ∀ s, Matches F (bp s) (N j) (N j) := by
    induction j using Fin.induction with
    | zero => exact start
    | succ i ih =>
      have p := fun s => next s i (ih s)
      rwa [← collapse p] at p
  exact ⟨fun j => (self j Classical.ofNonempty).steady,
    fun i => collapse fun s => next s i (self _ s)⟩

end Chi
end OAI.NumberTheory.ShaFiniteness
