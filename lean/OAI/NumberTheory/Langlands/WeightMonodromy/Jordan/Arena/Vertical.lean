module

public import OAI.NumberTheory.Langlands.WinDefs
public import OAI.NumberTheory.Langlands.Basket
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Vertical grading

In an arena assembled from a basket of window intervals, grade by a depth grid
in each basket component (same grade index set throughout). Output another
basket of intervals, with each shrunken component an individual summand.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

/-- Interval of depths. -/
structure Zone where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

variable {X Y : Win C} {I J : Zone}

namespace Zone

def size (I : Zone) : ℝ := I.hi - I.lo

theorem size_nonneg (I : Zone) : 0 ≤ I.size := sub_nonneg.mpr I.le

def Sub (J I : Zone) : Prop := I.lo ≤ J.lo ∧ J.hi ≤ I.hi

abbrev atW (I : Zone) (X : Win C) : C := X I.lo I.hi

/-- Ordinary depth subobject at d (used when d is in I). -/
def through (I : Zone) (X : Win C) (d : ℝ) : Sb (I.atW X) :=
  (X.ch I.lo d I.lo I.hi).range

theorem through_mono (I : Zone) (X : Win C) {d e} (h : d ≤ e) (he : e ≤ I.hi) :
    I.through X d ≤ I.through X e := by
  rw [through, ← X.ch_trans le_rfl h le_rfl he]
  exact Mor.range_seq_le ..

theorem through_lo (I : Zone) (hx : Win.Exact X) :
    I.through X I.lo = ⊥ := by
  simp [through, hx.ch_zero le_rfl I.le le_rfl]

theorem through_hi (I : Zone) (X : Win C) :
    I.through X I.hi = ⊤ := by simp [through]

/-- Ordinary cut to a subinterval. -/
def cut (I J : Zone) (X : Win C) : RelA (I.atW X) (J.atW X) :=
  (X.ch I.lo J.hi I.lo I.hi).asRel.flip ≫ᵣ (X.ch I.lo J.hi J.lo J.hi).asRel

theorem dom_cut (I J : Zone) (X : Win C) :
    (I.cut J X).dom = I.through X J.hi := by
  simp [cut, RelA.dom_seq, through]

theorem range_cut (h : J.Sub I) (hx : Win.Exact X) :
    (I.cut J X).range = ⊤ := by
  simp [cut, RelA.range_seq, (hx.epic h.1 J.hi).range]

theorem mulVal_cut (h : J.Sub I) (hx : Win.Exact X) :
    (I.cut J X).mulVal = ⊥ := by
  simp [cut, RelA.mulVal_seq, (hx.monic I.lo h.2).ker]

theorem ker_cut (h : J.Sub I) (hx : Win.Exact X) :
    (I.cut J X).ker = I.through X J.lo := by
  have hs := ExactA.iff_range.mp (hx.cut h.1 J.le).exact
  simp [cut, RelA.ker_seq, through, ← hs, ← Mor.range_seq, X.ch_trans le_rfl J.le le_rfl h.2]

theorem maps_cut (h : J.Sub I) (f : Mor X Y) :
    (I.cut J X).Maps (I.cut J Y) (f.seg I.lo I.hi) (f.seg J.lo J.hi) := by
  simp only [cut, RelA.Maps, RelA.seq_rel, RelA.flip_rel, RelA.asRel_rel]
  rintro _ _ ⟨z, rfl, rfl⟩
  exact ⟨f.seg _ _ z, by rw [← Mor.seq_apply, ← f.seg_nat le_rfl h.2, Mor.seq_apply],
    by rw [← Mor.seq_apply, ← f.seg_nat h.1 le_rfl, Mor.seq_apply]⟩

theorem through_le_cut (h : J.Sub I) (hx : Win.Exact X)
    {d} (hd : d ≤ J.hi) :
    J.through X d ≤ (I.cut J X).push (I.through X d) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hx.epic h.1 d y
  refine ⟨X.ch I.lo d I.lo I.hi x, ⟨x, rfl⟩, ?_⟩
  simp only [cut, RelA.seq_rel, RelA.flip_rel, RelA.asRel_rel]
  refine ⟨X.ch I.lo d I.lo J.hi x, ?_, ?_⟩
  · rw [← Mor.seq_apply, X.ch_trans le_rfl hd le_rfl h.2]
  · rw [← Mor.seq_apply, X.ch_trans le_rfl hd h.1 le_rfl, ← Mor.seq_apply,
      X.ch_trans h.1 le_rfl le_rfl hd]

variable [Measured C] {r : ℝ}

theorem len_at (I : Zone) (hx : Win.Law X r) :
    len C (I.atW X) = I.size * r := hx.len I.le

theorem len_through (hx : Win.Law X r) {d} (hl : I.lo ≤ d) (hh : d ≤ I.hi) :
    (len C).sb (I.through X d) = (d - I.lo) * r :=
  ((len C).rk_monic (hx.toExact.monic I.lo hh)).trans (hx.len hl)

end Zone

structure Grid (I : Zone) (n : ℕ) where
  pt : Fin (n + 2) → ℝ
  start : pt 0 = I.lo
  finish : pt (Fin.last (n + 1)) = I.hi
  mono : Monotone pt

variable {n : ℕ}

def Grid.layer (g : Grid I n) (i : Fin (n + 1)) : Zone :=
  ⟨g.pt i.castSucc, g.pt i.succ, g.mono (Nat.le_succ _)⟩

theorem Grid.le_hi (g : Grid I n) (i) : g.pt i ≤ I.hi := by
  rw [← g.finish]; exact g.mono (Fin.le_last _)

theorem Grid.sub (g : Grid I n) (i) : (g.layer i).Sub I :=
  ⟨g.start.symm.trans_le (g.mono (Fin.zero_le _)), g.le_hi _⟩

/-- Lane property: vertical grading carries the ordinary cut. -/
def Lane {A B : C} (G : Grading A B (Fin (n + 1))) (i : Fin (n + 1)) (X : Win C) (I J : Zone)
    (f : Mor (I.atW X) A) (g : Mor (J.atW X) B) : Prop :=
  (I.cut J X).Maps (G.cut i) f g

namespace Vertical

variable {α : Type*} [Finite α] {Z : α → Win C} {K : α → Zone}
    {A : C} (P : On (fun a => (K a).atW (Z a)) A)
    (g : ∀ a, Grid (K a) n) (hx : ∀ a, Win.Exact (Z a))

private def level (i : Fin (n + 2)) : Sb A :=
  P.collect fun a => (K a).through (Z a) ((g a).pt i)

private theorem mono : Monotone (level P g) :=
  fun _ _ hij => P.collect_mono (fun a =>
    Zone.through_mono _ _ ((g a).mono hij) ((g a).le_hi _))

include hx in
private theorem lo : level P g 0 = ⊥ := by
  simp [level, Grid.start, Zone.through_lo _ (hx _)]

private theorem hi : level P g (Fin.last _) = ⊤ := by
  simp [level, Grid.finish, Zone.through_hi]

/-- Existence of the vertically graded arena with specified basket. -/
theorem exists_vertical (P : On (fun a => (K a).atW (Z a)) A)
    (g : ∀ a, Grid (K a) n) (hx : ∀ a, Win.Exact (Z a)) :
    ∃ (B : C) (Q : On (fun p : Fin (n + 1) × α => ((g p.2).layer p.1).atW (Z p.2)) B)
      (G : Grading A B (Fin (n + 1))), ∀ i a,
        Lane G i (Z a) (K a) ((g a).layer i) (P.incl a) (Q.incl (i, a)) := by
  let layer i a := ((g a).layer i).atW (Z a)
  let Y i := bipro (layer i)
  let c i : RelA A (bipro Y) :=
    P.iso.hom.asRel ≫ᵣ (RelA.pi (fun a => (K a).cut ((g a).layer i) (Z a))) ≫ᵣ
      (bipro.incl Y i).asRel
  have dom (i) : (c i).dom = level P g i.succ := by
    simp [c, RelA.dom_seq, Zone.dom_cut, level, P.collect_eq, Y, layer]
    rfl
  have range (i) : (c i).range = (bipro.split Y).block i := by
    simp [c, RelA.range_seq, Zone.range_cut ((g _).sub _) (hx _), P.iso.hom_epic.range, Y, layer]
  have mv (i) : (c i).mulVal = ⊥ := by
    simp [c, RelA.mulVal_seq, Zone.mulVal_cut ((g _).sub _) (hx _), Y, layer]
  have ker (i) : (c i).ker = level P g i.castSucc := by
    simp [c, RelA.ker_seq, (bipro.incl_monic _ _).ker, Zone.ker_cut ((g _).sub _) (hx _),
      level, P.collect_eq, Y, layer]
    rfl
  let Q := (On.canon Y).flattenProd (fun i => On.canon (layer i))
  refine ⟨bipro Y, Q, ⟨_, c, range, mv, ?_, ?_⟩, ?_⟩
  · intro i
    rw [ker]
    apply le_antisymm
    · induction i using Fin.cases with
      | zero => simp [lo P g hx]
      | succ i =>
        exact (dom i.castSucc).symm.le.trans <| Finset.le_sup (f := fun j => (c j).dom)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ⟩)
    · apply Finset.sup_le
      intro j hj
      rw [dom]
      exact mono P g (show j < i from (Finset.mem_filter.mp hj).2)
  · apply top_unique
    rw [← hi P g]
    exact (dom (Fin.last _)).symm.le.trans (Finset.le_sup (f := fun j => (c j).dom)
      (Finset.mem_univ _))
  · intro i a x y h
    let R d := (K d).cut ((g d).layer i) (Z d)
    change (c i) _ _
    exact ⟨_, by rw [RelA.asRel_rel, ← Mor.seq_apply, P.incl_iso_hom],
      _, RelA.maps_incl_pi R a h, (Mor.seq_apply ..).symm⟩

end Vertical

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
