module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Welcomes
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Extending arrows from generators on a positive grid

If arrows on the grid observations have prescribed composites from a
generating family, they arise upstairs: use Welcomes to lift the graph.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open CategoryTheory.Langlands

open Pair
open scoped Ac

theorem exactOn_iff {E : Ac} [Abel E] {X Y : ℕ → E}
    {d : ∀ i, Mor (X i) (X (i+1))} {e : ∀ i, Mor (Y i) (Y (i+1))}
    (f : ∀ i, Mor (X i) (Y i)) (m : ∀ i, (f i).Monic)
    (sq : ∀ i, f i ≫ₐ e i = d i ≫ₐ f (i+1)) :
    ExactOn e (fun i => (f i).range) ↔ ExactChain d := by
  have k i : (e i).ker ⊓ (f i).range = (f i).push (d i).ker := by
    rw [← Mor.push_pull, ← Mor.ker_seq, sq, Mor.ker_seq, (m _).ker, Mor.pull_bot]
  have r i : (e i).push (f i).range = (f (i+1)).push (d i).range := by
    rw [← Mor.range_seq, sq, Mor.range_seq]
  constructor
  · intro h
    constructor
    · rw [Mor.monic_iff_ker, ← (m 0).push_injective.eq_iff, ← k, Mor.push_bot]
      exact h.zero
    · intro i
      rw [ExactA.iff_range, ← (m _).push_injective.eq_iff, ← k, ← r]
      exact (h.succ i).symm
  · intro h
    constructor
    · rw [k, h.monic.ker, Mor.push_bot]
    · intro i
      rw [k, r, (h.exact i).range]

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
  {G : Grid s C E} {X Y : C.ac}

private theorem ext_of_span {X Y : E} {u v : Mor X Y}
    {J : Type} {A : J → E} (f : ∀ j, Mor (A j) X)
    (span : ∀ S : Sb X, (∀ j, (f j).range ≤ S) → S = ⊤)
    (eqs : ∀ j, f j ≫ₐ u = f j ≫ₐ v) : u = v := by
  have eq : (aid X).range ≤ (u-v).ker := by
    rw [span (u-v).ker]
    · exact le_top
    · intro j
      rw [Mor.range_le_ker_iff, Mor.seq_sub, eqs, sub_self]
  rwa [Mor.range_le_ker_iff, Mor.aid_seq, sub_eq_zero] at eq

private theorem retract {X Y Z : E} {i : Mor X Y} {p : Mor Y X} {m : Mor Z Y}
    (e : i ≫ₐ p = aid X) (hm : m.Monic) (r : m.range = i.range) :
    (m ≫ₐ p).IsIso ∧ (m ≫ₐ p) ≫ₐ i = m := by
  have eq : (m ≫ₐ p) ≫ₐ i = m := by
    have : m.range ≤ (p ≫ₐ i - aid Y).ker := by
      rw [r, Mor.range_le_ker_iff, Mor.seq_sub, ← Mor.seq_assoc, e, Mor.aid_seq, Mor.seq_aid,
        sub_self]
    rwa [Mor.range_le_ker_iff, Mor.seq_sub, ← Mor.seq_assoc, Mor.seq_aid, sub_eq_zero] at this
  refine ⟨Mor.isIso_iff.mpr ⟨?_,?_⟩,eq⟩
  · have : ((m ≫ₐ p) ≫ₐ i).Monic := by rwa [eq]
    exact this.of_seq
  · rw [Mor.epic_iff_range, Mor.range_seq, r, ← Mor.range_seq, e]
    simp

open bip in
theorem graph_lift (hg : G.Good) (hw : G.Welcomes) (hx : G.Pos X) (hy : G.Pos Y)
    {J : Type} {A : J → C.ac} (f : ∀ j, Mor (A j) X) (b : ∀ j, Mor (A j) Y)
    (g : ∀ l, Mor (G.eval l X) (G.eval l Y))
    (ha : ∀ j, G.Pos (A j))
    (span : ∀ l, ∀ S : Sb (G.eval l X), (∀ j, ((G.eval l).map (f j)).range ≤ S) → S = ⊤)
    (sq : ∀ l j, (G.eval l).map (f j) ≫ₐ g l = (G.eval l).map (b j)) :
    ∃ a : Mor X Y, ∀ l, (G.eval l).map a = g l := by
  have pos : G.Pos (bip X Y) := hg.ext hx hy (C.biprod_tri _ _).ext
  let F (j : J) := lift (f j) (b j)
  let i (l) : Mor (G.eval l X) (G.eval l (bip X Y)) :=
    (G.eval l).map inl + g l ≫ₐ (G.eval l).map inr
  have t (l j) : (G.eval l).map (f j) ≫ₐ i l = (G.eval l).map (F j) := by
    unfold i F lift
    rw [Mor.seq_add, ← Mor.seq_assoc, sq, AF.map_add, AF.map_seq, AF.map_seq]
  have e (l) : i l ≫ₐ (G.eval l).map fst = aid _ := by
    unfold i
    rw [Mor.add_seq, Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq, inl_fst, inr_fst]
    simp
  have m (l) : (i l).Monic :=
    by
      have : (i l ≫ₐ (G.eval l).map fst).Monic := by
        rw [e]
        exact (Mor.IsIso.aid _).monic
      exact this.of_seq
  have ex (k) :
      ExactOn (G.edge (bip X Y) k) (fun n => (i (s.atTerm k n)).range) := by
    refine (exactOn_iff _ (fun n => m _) ?_).mpr (hg.tests hx k)
    intro n
    refine ext_of_span _ (span _) ?_
    intro j
    rw [← Mor.seq_assoc, t, G.edge_natural, ← Mor.seq_assoc _ (G.edge _ _ _), G.edge_natural,
      Mor.seq_assoc, t]
  have lub (l) : IsLUB (Set.range fun j => ((G.eval l).map (F j)).range) (i l).range := by
    simp only [← t, Mor.range_seq]
    constructor
    · rintro _ ⟨j,rfl⟩
      rw [← Mor.push_top]
      exact (i l).push_mono le_top
    · intro S hS
      rw [← Mor.push_top]
      apply ((i l).gc _ _).mpr
      exact (span l _ (fun j => ((i l).gc _ _).mp (hS ⟨j,rfl⟩))).ge
  obtain ⟨Z,M,hM,r⟩ := hw F (fun l => (i l).range) pos ha lub ex
  have iso : (M ≫ₐ fst).IsIso := by
    refine hg.conservative hM.source hx (fun l => ?_)
    rw [AF.map_seq]
    exact (retract (e l) (hM.monic l) (r l)).1
  obtain ⟨inv,_,right⟩ := iso
  refine ⟨(inv ≫ₐ M) ≫ₐ snd, fun l => ?_⟩
  have q := (retract (e l) (hM.monic l) (r l)).2
  rw [AF.map_seq, AF.map_seq, ← q, ← Mor.seq_assoc _ _ (i l), ← AF.map_seq, ← AF.map_seq]
  rw [right, AF.map_aid, Mor.aid_seq]
  unfold i
  rw [Mor.add_seq, Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq, inl_snd, inr_snd]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
