module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShellLaw

/-! # Sampling also in dimension zero -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall Filter Topology Shell

lemma Shell.supplies_zero {K : Type} [NontriviallyNormedField K] {S : Shell 0 K}
    (h : S.Good) {ε : ℝ} (hε : 0 < ε) (ratio curve) :
    S.Supplies ε ratio curve := by
  intro U _ op ne
  refine ⟨U,Set.Subset.refl _,op,ne,?_⟩
  intro d _ _ T ht _ q _
  refine eventually_mem_nhdsWithin.mono fun j hj => ?_
  have hδ := mul_pos (show 0 < j from hj) (sub_pos.mpr ht.depths.2.1)
  by_cases ne : ∃ x, S.At d x
  · obtain ⟨⟨y,t⟩,hx⟩ := ne
    have degree := h.bound y {t} (by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact hx.1)
    simp at degree
    have close (x y) : T.Close x y := fun i => Fin.elim0 i
    refine ⟨[⟨y,t⟩],by simpa,by simp; nlinarith,_,hδ,fun x hx =>
      ⟨x,hx,close _ _,fun _ _ hh => ⟨_,List.mem_singleton.mpr rfl,_,hx,close _ _,hh⟩⟩⟩
  · have degree := h.bound 0 ∅ (by simp)
    simp at degree
    exact ⟨[],by simp,by simp; positivity,_,hδ,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem ShellLaw.all [ShellLaw] {G : Ground} (F : FieldOver G)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ratio > 1, ∀ S : Shell r F.K, S.Good → S.Supplies ε ratio S.Curve := by
  cases r with
  | zero => exact ⟨2,by norm_num,fun _ h => Shell.supplies_zero h hε _ _⟩
  | succ r => exact ShellLaw.supplies F _ (Nat.succ_pos _) _ hε

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
