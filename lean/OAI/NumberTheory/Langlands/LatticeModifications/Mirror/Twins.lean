module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inserts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Board test comparison

To compare tests, put both batteries in the box (at no cost, by rank).
For each axis independently, choose a battery. Splitting passes to
each such twin mix, hence we compare one fresh axis at a time.

Supplies also splitting for canonical placements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {α ι κ : Type}

namespace Mirror
open Palet RotorSet

variable {Y : α → N}

namespace Mixer
variable {r s : Mixer Y} {j : α} {x : Spigot (Y j)}

theorem Split.of_carries (hs : s.Split j x) (e : IsoA r.C s.C)
    (h : ∀ i, Carries e.hom (r.send i) (s.send i)) :
    r.Split j x := by
  rw [split_iff] at hs ⊢
  obtain ⟨t,f,k⟩ := hs
  exact ⟨t,e.trans f,fun i => (h i).seq (k i)⟩

section
variable {P U V : N} {u : Mor U (P ⊗ₒ U)} {v : Mor V (P ⊗ₒ V)}

theorem back {e : IsoA U V} (h : Carries e.hom u v) :
    Carries e.inv v u :=
  h.cancel e.hom_isIso (by rw [e.hom_inv]; exact carries_aid _)

theorem braid (u : Mor U (P ⊗ₒ U)) (V : N) :
    Carries (tBraid U V).hom (pad u V) (last u V) :=
  carries_carry _ _

theorem swap (u : Mor U (P ⊗ₒ U)) (V : N) :
    Carries (tBraid V U).hom (last u V) (pad u V) := by
  simp only [Carries,last,pad,carry]
  strings

theorem natural_last {f : Mor U V} (hf : Carries f u v) {A B : N} (g : Mor A B) :
    Carries (g ⊗ₐ f) (last u A) (last v B) :=
  (braid u A).cancel (IsoA.hom_isIso _) (by
    have sq : (tBraid U A).hom ≫ₐ g ⊗ₐ f = f ⊗ₐ g ≫ₐ (tBraid V B).hom := by strings
    rw [sq]
    exact (hf.tensor g).seq (braid _ _))

theorem unpad_right (u : Mor U (P ⊗ₒ U)) (A B : N) :
    Carries (tAssoc ..).inv (last (last u B) A) (last u (A ⊗ₒ B)) := by
  simp only [Carries,last,pad,carry]
  strings

theorem unpad_mid (u : Mor U (P ⊗ₒ U)) (A B : N) :
    Carries (tAssoc ..).inv (last (pad u B) A) (pad (last u A) B) := by
  simp only [Carries,last,pad,carry]
  strings

end

@[instance_reducible]
def twin (r s : Mixer Y) (a : α → Bool) : Mixer Y where
  C := r.C ⊗ₒ s.C
  send i := if a i then last (s.send i) r.C else pad (r.send i) s.C

theorem twin_swap (r s : Mixer Y) (a : α → Bool) (i) :
    Carries (tBraid ..).hom ((r.twin s a).send i) ((s.twin r (fun i => !(a i))).send i) := by
  cases e : a i
  · simpa [twin,e] using braid (r.send i) s.C
  · simpa [twin,e] using swap (s.send i) r.C

theorem twin_right (a : α → Bool) (hs : s.Split j x) (ha : a j = true) :
    (r.twin s a).Split j x := by
  obtain ⟨B,e,hg,h⟩ := hs
  refine ⟨r.C ⊗ₒ B, ((IsoA.refl _).tensor e).trans (tAssoc ..).symm, ?_, fun i hi => ?_⟩
  · simp only [twin, ha, ite_true]
    exact (natural_last hg (aid r.C)).seq (unpad_right ..)
  · cases eq : a i
    · refine ⟨pad (r.send i) B, ?_⟩
      simp [twin,eq]
      exact ((carries_aid (r.send i)).tensor e.hom).seq (back (carries_assoc ..))
    · obtain ⟨w,k⟩ := h i hi
      refine ⟨last w r.C, ?_⟩
      simp [twin,eq]
      exact (natural_last k (aid r.C)).seq (unpad_mid ..)

theorem twin_left (a : α → Bool) (hr : r.Split j x) (ha : a j = false) :
    (r.twin s a).Split j x :=
  (twin_right (r := s) (fun i => !(a i)) hr (by simp [ha])).of_carries
    (tBraid ..) (twin_swap r s a)

section
variable [Fintype α] [DecidableEq α] {rank : N → ℝ}
open Finset

theorem of_rotorSet (h : Spigot.IsRank rank) (hu : rank (tUnit N) = 1)
    {R : RotorSet Y} (hR : R.Valid univ) {x : ∀ i, Spigot (Y i)}
    (hx : ∀ i, rank (x i).carrier = 1)
    (e : ∀ i, IsoA (x i).carrier (R.book.v {i}))
    (he : ∀ i, Carries (e i).hom (x i).val (R.turn {i} i)) :
    (⟨_, R.turn univ⟩ : Mixer Y).Runs rank x where
  one := by
    suffices ∀ A, rank (R.book.v A) = 1 from this _
    intro A
    induction A using Finset.induction_on with
    | empty => rw [← h.iso hR.strong.unit_iso.iso, hu]
    | @insert i A hi ih =>
        have p : CatWords {i} A (Insert.insert i A) := ⟨by simpa,by simp⟩
        rw [← h.iso (hR.strong.mul_iso p (subset_univ _)).iso,
          h.tensor, ih, mul_one, ← h.iso (e i), hx]
  single := hx
  split j := by
    let A := univ \ {j}
    have p : CatWords A {j} univ := (cat_sdiff (subset_univ _)).symm
    let g := ((IsoA.refl _).tensor (e j)).trans (hR.strong.mul_iso p (subset_univ _)).iso
    refine ⟨R.book.v A, g.symm, back (e := g) ?_, fun i ne =>
      ⟨R.turn A i, back (e := g) ?_⟩⟩
    · have k : Carries (R.book.mul A {j} univ) (last (R.turn {j} j) _) (R.turn univ j) := by
        rw [hR.strong.braid p (subset_univ _)]
        exact (swap ..).seq (hR.carries p.symm (subset_univ _) (by simp))
      exact (natural_last (he j) (aid _)).seq k
    · exact ((carries_aid _).tensor (e j).hom).seq (hR.carries p (subset_univ _) (by simp [A,ne]))

end

theorem make_runs [Finite α] {rank : N → ℝ}
    (h : Spigot.IsRank rank) (hu : rank (tUnit N) = 1)
    {x : ∀ i, Spigot (Y i)} (hx : ∀ i, rank (x i).carrier = 1) :
    (Mixer.make x).Runs rank x := by
  classical
  let := Fintype.ofFinite α
  exact of_rotorSet h hu (RotorSet.make_valid (fun i => (x i).val) _) hx
    (tensorBook.one _) (RotorSet.make_single (fun i => (x i).val))

end Mixer

namespace Board

variable [Finite ι] [Finite κ] {X : ι → N} {Z : κ → N}
variable {b : Board Y X Z} {G : Palet N C}

theorem test_le [Finite α] {x y : ∀ j, Spigot (Y j)} {r s : Mixer Y}
    (hb : b.Valid) (hx : r.Runs G.rank x) (hy : s.Runs G.rank y) (h : ∀ j, G.Beats (x j) (y j))
    (A : ∀ i, G.Cut (X i)) (B : ∀ j, G.Cut (Z j)) :
    b.test G A B s ≤ b.test G A B r := by
  classical
  have step (a : Finset α) :
      b.test G A B (r.twin s (· ∈ a)) ≤ b.test G A B r := by
    induction a using Finset.induction_on with
    | empty =>
        simp only [Finset.notMem_empty, decide_false]
        change b.test G A B (r.watch s.C) ≤ _
        rw [test_watch,hy.one,mul_one]
    | @insert j a hj ih =>
        refine le_trans ?_ ih
        refine b.exchange G A B hb (Mixer.twin_left _ (hx.split j) (by simpa))
          (Mixer.twin_right _ (hy.split j) (by simp)) (.refl _) ?_ (h j)
        intro i ne
        simpa [Mixer.twin,ne] using carries_aid ((r.twin s (· ∈ a)).send i)
  let := Fintype.ofFinite α
  specialize step Finset.univ
  simp only [Finset.mem_univ, decide_true] at step
  have t := b.test_carry G A B (r.twin s (fun _ => true)) (s.twin r (fun _ => false))
    (tBraid ..) (Mixer.twin_swap r s (fun _ => true))
  rw [t] at step
  change b.test G A B (s.watch r.C) ≤ _ at step
  rwa [test_watch,hx.one,mul_one] at step

end Board

theorem boardKit : BoardKit where
  make_runs h hu _ _ _ _ hx := Mixer.make_runs h hu hx
  test_le := Board.test_le

end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications
