module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Free-cut rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store}
  (W : Stock K S) {X Y X' Y' : K}

def cage (Y : K) (u : Sb (W.F X)) : Sb (W.F (X ⊗ₒ Y)) :=
  W.port.ten.cylSb Y u

def cell (X : K) (v : Sb (W.F Y)) : Sb (W.F (X ⊗ₒ Y)) :=
  (W.F.map (tBraid X Y).hom).pull (W.cage X v)

def rect (u : Sb (W.F X)) (v : Sb (W.F Y)) : Sb (W.F (X ⊗ₒ Y)) :=
  W.cage Y u ⊔ W.cell X v

@[simp] theorem cage_top (Y : K) : W.cage Y (⊤ : Sb (W.F X)) = ⊤ := W.port.ten.cyl_top _
@[simp] theorem cage_bot (Y : K) : W.cage Y (⊥ : Sb (W.F X)) = ⊥ := W.port.ten.cyl_bot _
theorem cage_inf (Y : K) (u v : Sb (W.F X)) :
    W.cage Y (u ⊓ v) = W.cage Y u ⊓ W.cage Y v :=
  W.port.ten.cyl_inf ..

theorem cage_pull (Y : K) (f : W.arr X X') (u : Sb (W.F X')) :
    W.cage Y (f.pull u) = (W.A.wr f Y).pull (W.cage Y u) :=
  W.port.ten.cyl_pull ..

theorem cage_ker (Y : K) (f : W.arr X X') :
    W.cage Y f.ker = (W.A.wr f Y).ker := by
  simpa using W.cage_pull Y f ⊥

@[simp] theorem cell_top (X : K) : W.cell X (⊤ : Sb (W.F Y)) = ⊤ := by simp [cell]

@[simp] theorem cell_bot (X : K) : W.cell X (⊥ : Sb (W.F Y)) = ⊥ := by
  rw [cell, cage_bot, Mor.pull_bot]
  exact (W.F.iso _).hom_monic.ker

theorem cell_inf (X : K) (u v : Sb (W.F Y)) :
    W.cell X (u ⊓ v) = W.cell X u ⊓ W.cell X v := by
  simp only [cell, cage_inf, Mor.pull_inf]

theorem cell_pull (X : K) (g : W.arr Y Y') (u : Sb (W.F Y')) :
    W.cell X (g.pull u) = (W.A.wl X g).pull (W.cell X u) := by
  rw [cell, cell, cage_pull, ← Mor.seq_pull, ← Mor.seq_pull, Active.wl_braid]

theorem cell_ker (X : K) (g : W.arr Y Y') :
    W.cell X g.ker = (W.A.wl X g).ker := by
  simpa using W.cell_pull X g ⊥

theorem cage_free (u : Sb (W.F X)) (hu : W.ctrl.Supports ⊥ u)
    (g : W.arr Y Y') :
    (W.A.wl X g).push (W.cage Y u) ≤ W.cage Y' u :=
  W.ctrl.apart hu (W.stored.supports_top g) disjoint_bot_left

theorem cell_free (v : Sb (W.F Y)) (hv : W.ctrl.Supports ⊥ v)
    (f : W.arr X X') :
    (W.A.wr f Y).push (W.cell X v) ≤ W.cell X' v := by
  rw [Mor.push_le_iff, cell, cell, ← Mor.seq_pull, Active.wr_braid, Mor.seq_pull]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp (W.cage_free v hv f))

private theorem push_eq {a b : W.C} (f : Mor a b) (g : Mor b a) (e : g ≫ₐ f = aid b)
    (u : Sb a) (v : Sb b)
    (hu : f.push u ≤ v) (hv : g.push v ≤ u) :
    f.push u = v := by
  refine le_antisymm hu ?_
  have h := f.push_mono hv
  rwa [← Mor.seq_push, e, Mor.aid_push] at h

variable [W.Sound]

theorem rect_left (u : Sb (W.F X)) (hu : W.ctrl.Supports ⊥ u)
    (g : W.arr Y Y') (hg : g.Epic) :
    W.rect u g.ker = (W.A.wl X g).pull (W.cage Y' u) := by
  obtain ⟨t, ht⟩ := Sound.split _ hg
  have e : (W.A.wl X g).push (W.cage Y u) = W.cage Y' u :=
    W.push_eq _ _ (by rw [← Active.wl_seq, ht, Active.wl_aid]) _ _
      (W.cage_free u hu g) (W.cage_free u hu t)
  rw [← e, Mor.pull_push, rect, cell_ker]

theorem rect_right (v : Sb (W.F Y)) (hv : W.ctrl.Supports ⊥ v)
    (f : W.arr X X') (hf : f.Epic) :
    W.rect f.ker v = (W.A.wr f Y).pull (W.cell X' v) := by
  obtain ⟨t, ht⟩ := Sound.split _ hf
  have e : (W.A.wr f Y).push (W.cell X v) = W.cell X' v :=
    W.push_eq _ _ (by rw [← Active.wr_seq, ht, Active.wr_aid]) _ _
      (W.cell_free v hv f) (W.cell_free v hv t)
  rw [← e, Mor.pull_push, rect, cage_ker, sup_comm]

theorem ker_map (f : W.arr X X') (g : W.arr Y Y') (hf : f.Epic)
    (hg : W.ctrl.Supports ⊥ g.ker) :
    (W.A.map f g).ker = W.rect f.ker g.ker := by
  rw [Active.map, Mor.ker_seq, W.rect_right _ hg _ hf, cell_ker]

theorem has_ker (u : Sb (W.F X)) : ∃ Y, ∃ f : W.arr X Y, f.Epic ∧ f.ker = u := by
  obtain ⟨Y, ⟨i⟩⟩ := W.essSurj u.quot
  exact ⟨Y, u.proj ≫ₐ i.inv, u.proj_epic.seq i.inv_epic, by
    rw [Mor.ker_seq, i.inv_monic.ker, Mor.pull_bot, Sb.ker_proj]⟩

/-- Gluing in the first variable. -/
theorem rect_glue_left {ι : Type*}
    (s : Finset ι) (a : ι → Sb (W.F X)) (u : Sb (W.F X)) (v : Sb (W.F Y))
    (hu : W.ctrl.Supports ⊥ u)
    (ha : ∀ i ∈ s, W.ctrl.Supports ⊥ (a i))
    (e : s.inf a = u) (l)
    (h : ∀ i ∈ s, l ≤ W.rect (a i) v) :
    l ≤ W.rect u v := by
  obtain ⟨Y', g, hg, rfl⟩ := W.has_ker v
  rw [W.rect_left u hu _ hg, ← Mor.push_le_iff, ← e]
  let H : InfTopHom _ _ := {
    toFun := fun a : Sb (W.F X) => W.cage Y' a
    map_inf' := W.cage_inf Y'
    map_top' := W.cage_top Y'
  }
  change _ ≤ H _
  rw [map_finset_inf]
  refine Finset.le_inf fun i hi => ?_
  specialize h i hi
  rw [W.rect_left _ (ha i hi) _ hg, ← Mor.push_le_iff] at h
  exact h

theorem rect_glue_right {ι : Type*}
    (s : Finset ι) (b : ι → Sb (W.F Y)) (u : Sb (W.F X)) (v : Sb (W.F Y))
    (hv : W.ctrl.Supports ⊥ v)
    (hb : ∀ i ∈ s, W.ctrl.Supports ⊥ (b i))
    (e : s.inf b = v) (l)
    (h : ∀ i ∈ s, l ≤ W.rect u (b i)) :
    l ≤ W.rect u v := by
  obtain ⟨X', f, hf, rfl⟩ := W.has_ker u
  rw [W.rect_right v hv _ hf, ← Mor.push_le_iff, ← e]
  let H : InfTopHom _ _ := {
    toFun := fun b : Sb (W.F Y) => W.cell X' b
    map_inf' := W.cell_inf X'
    map_top' := W.cell_top X'
  }
  change _ ≤ H _
  rw [map_finset_inf]
  refine Finset.le_inf fun i hi => ?_
  specialize h i hi
  rw [W.rect_right _ (hb i hi) _ hf, ← Mor.push_le_iff] at h
  exact h

end OAI.NumberTheory.Langlands.Stock
