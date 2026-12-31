module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Gate

/-!
# Finite gate overlaps
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

namespace Policy
variable (p : B.Policy)
include p

lemma latch_meet {α : Type*} [Finite α] {a} {g : α → B.Site → ℝ}
    (ha : B.Latch a) (hg : ∀ j, B.Latch (g j)) :
    ∃ b, B.Latch b ∧
      (∀ s u, u ≤ b s ↔ u ≤ a s ∧ ∀ j, u ≤ g j s) ∧
      (∀ s, 0 < b s ↔ 0 < a s ∧ ∀ j, 0 < g j s) := by
  classical
  cases nonempty_fintype α
  suffices h : ∀ I : Finset α, ∃ b, B.Latch b ∧
      (∀ s u, u ≤ b s ↔ u ≤ a s ∧ ∀ j ∈ I, u ≤ g j s) ∧
      (∀ s, 0 < b s ↔ 0 < a s ∧ ∀ j ∈ I, 0 < g j s) by
    simpa using h Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨a,ha,by simp,by simp⟩
  | @insert j I _ ih =>
    obtain ⟨b,h,l,t⟩ := ih
    refine ⟨_,p.latch_inf (hg j) h,fun s u => ?_,fun s => ?_⟩
    · rw [Pi.inf_apply,le_inf_iff,l,Finset.forall_mem_insert]
      exact and_left_comm
    · rw [Pi.inf_apply,lt_inf_iff,t,Finset.forall_mem_insert]
      exact and_left_comm

lemma latch_conj {α : Type*} [Finite α] {g : α → B.Site → ℝ}
    (hg : ∀ j, B.Latch (g j)) :
    ∃ b, B.Latch b ∧ ∀ s, 0 < b s ↔ ∀ j, 0 < g j s := by
  obtain ⟨i⟩ := p.inhabited
  obtain ⟨b,h,_,t⟩ := p.latch_meet (p.jamb_depth i).latch hg
  exact ⟨b,h,fun s => (t s).trans (and_iff_right (p.positive i))⟩

lemma side_nonempty {a} (ha : B.Jamb i a) {s} (hs : 0 < a s) :
    (B.side i a).Nonempty := by
  by_contra g
  have z : supp (B.rep i a) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun y hy => ?_)
    obtain ⟨x,rfl⟩ := (p.day i).sees ha.eff hy
    exact g ⟨x,hy⟩
  rw [← ha.has,ha.eff.of_empty (p.day i).good z,map_zero] at hs
  exact lt_irrefl _ hs

lemma coexist {α : Type*} [Finite α] {g : α → B.Site → ℝ}
    (hg : ∀ j, B.Jamb i (g j)) {s} (hs : ∀ j, 0 < g j s) :
    ∃ x, ∀ j, x ∈ B.side i (g j) := by
  obtain ⟨b,h,t⟩ := p.latch_conj (fun j => (hg j).latch)
  have := p.neBot
  obtain ⟨k,⟨f,hf⟩,h⟩ := ((B.eventually_below i).and (p.eventually_jamb h)).exists
  obtain ⟨x,hx⟩ := p.side_nonempty h ((t s).mpr hs)
  refine ⟨Space.ptMap f.sp x,fun j => ?_⟩
  have hx' := p.side_sub h (p.jamb_above (hg j) ⟨_,hf⟩)
    (fun s hb => (t s).mp hb j) hx
  rw [p.side_move (hg j) hf] at hx'
  exact hx'

/-- Uniform strict covering by compactness of readings. -/
lemma uniform_costs {α : Type*} {g : α → B.Site → ℝ}
    (hg : ∀ j, g j ∈ B.costs) (cov : ∀ s, ∃ j, 0 < g j s) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, ∃ j, c ≤ g j s := by
  by_contra! h
  obtain ⟨u,_,hu,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose s bad using fun n => h (u n) (hu n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨x,l⟩ := p.limit (U.map s)
  obtain ⟨j,hj⟩ := cov x
  have lx : Tendsto (fun n => g j (s n)) U (𝓝 (g j x)) := tendsto_map'_iff.mp (l _ (hg j))
  exact hj.not_ge (le_of_tendsto_of_tendsto' lx (lim.mono_left (Ultrafilter.of_le _)) (fun n => (bad n j).le))

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
