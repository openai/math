module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitHeight

/-!
# Square box API

Index arithmetic and observables on a grid.
Following *Arithmetic estimates* and *p-adic Schanuel*;
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Filter Topology

variable {N : ℕ} {i j : ℤ × ℤ}

def bottom (N : ℕ) : ℤ × ℤ := (-(N:ℤ),-(N:ℤ))
def top (N : ℕ) : ℤ × ℤ := (N,N)

def total (i : ℤ × ℤ) : ℤ := i.1 + i.2

lemma in_iff : In N i ↔ bottom N ≤ i ∧ i ≤ top N := and_and_and_comm

lemma finite_box (N) : {i | In N i}.Finite := by
  simp only [in_iff]
  exact Set.finite_Icc ..

lemma in_zero (N) : In N (0,0) := by simp [In]

lemma in_bottom (N) : In N (bottom N) := by simp [bottom, In]

lemma in_top (N) : In N (top N) := by simp [top, In]

lemma in_one_zero (h : 1 ≤ N) : In N (1,0) := by simp only [In]; omega

lemma in_zero_one (h : 1 ≤ N) : In N (0,1) := by simp only [In]; omega

lemma in_one_one (h : 1 ≤ N) : In N (1,1) := by simp only [In]; omega

namespace In

lemma lower (hi : In N i) : bottom N ≤ i := (in_iff.mp hi).1

lemma upper (hi : In N i) : i ≤ top N := (in_iff.mp hi).2

lemma swap (hi : In N i) : In N i.swap := And.symm hi

lemma between (hi : In N i) (hj : In N j) {k} (h : i ≤ k) (g : k ≤ j) : In N k :=
  in_iff.mpr ⟨hi.lower.trans h, g.trans hj.upper⟩

lemma mono (hi : In N i) {M} (h : N ≤ M) : In M i := by
  unfold In at *
  omega

lemma inf (hi : In N i) (hj : In N j) : In N (i ⊓ j) :=
  in_iff.mpr ⟨le_inf hi.lower hj.lower, inf_le_left.trans hi.upper⟩

lemma sup (hi : In N i) (hj : In N j) : In N (i ⊔ j) :=
  in_iff.mpr ⟨hi.lower.trans le_sup_left, sup_le hi.upper hj.upper⟩

end In

lemma cover_iff : i ⋖ j ↔ j = i + (1,0) ∨ j = i + (0,1) := by
  have h {x y : ℤ} : x ⋖ y ↔ y = x + 1 := by
    rw [← Order.succ_eq_add_one]
    exact ⟨fun g => g.succ_eq.symm, fun e => e.symm ▸ Order.covBy_succ _⟩
  simp only [Prod.covBy_iff, h, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
  omega

lemma total_cover (h : i ⋖ j) : total j = total i + 1 := by
  rcases cover_iff.mp h with rfl | rfl <;> simp only [total, Prod.fst_add, Prod.snd_add] <;> omega

lemma rise (hi : In N i)
    (P : ℤ × ℤ → Prop) (start : P i)
    (step : ∀ ⦃k l⦄, In N k → In N l → i ≤ k → k ⋖ l → P k → P l)
    (hj : In N j) (le : i ≤ j) :
    P j := by
  rw [le_iff_reflTransGen_covBy] at le
  induction le with
  | refl => exact start
  | tail p h ih =>
    have s := le_iff_reflTransGen_covBy.mpr p
    have hk := hi.between hj s h.le
    exact step hk hj s h (ih hk)

def along (i : ℤ × ℤ) (d : ℤ) := i + (d,-d)

lemma along_zero (i : ℤ × ℤ) : along i 0 = i := by simp [along]

lemma along_add (i : ℤ × ℤ) (d e : ℤ) : along i (d+e) = along (along i d) e := by
  simp only [along, add_assoc, Prod.mk_add_mk, neg_add]

lemma along_total (i : ℤ × ℤ) (d : ℤ) : total (along i d) = total i := by
  simp [total, along]; abel

lemma In.along (hi : In N i) {d e : ℤ} (hd : In N (along i d)) (z : 0 ≤ e) (le : e ≤ d) :
    In N (along i e) := by
  simp only [In, Grid.along, Prod.fst_add, Prod.snd_add] at *
  omega

lemma along_eq (h : total i = total j) : along i (j.1 - i.1) = j := by
  unfold total at h
  simp only [along, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

namespace Diag

lemma left (h : Diag N i j) : In N i := h.1
lemma right (h : Diag N i j) : In N j := h.2.1
lemma eq (h : Diag N i j) : j = i + (1,-1) := h.2.2

lemma total_eq (h : Diag N i j) : total j = total i := by
  rw [h.eq]
  exact along_total i 1

lemma swap (h : Diag N i j) : Diag N j.swap i.swap := by
  refine ⟨h.right.swap,h.left.swap,?_⟩
  rw [h.eq]
  ext <;> simp

lemma along_succ {d : ℤ} (hi : In N (along i d)) (hj : In N (along i (d+1))) :
    Diag N (along i d) (along i (d+1)) :=
  ⟨hi, hj, along_add ..⟩

end Diag

lemma along_same {Z : Sort*} (f : ℤ × ℤ → Z) (hi : In N i)
    (step : ∀ ⦃k l⦄, Diag N k l → total k = total i → f k = f l)
    (hj : In N j) (h : total i = total j) : f i = f j := by
  have forward {k d} (hk : In N k) (e : total k = total i)
      (hl : In N (along k d)) (le : 0 ≤ d) : f k = f (along k d) := by
    induction d, le using Int.leInduction with
    | base => rw [along_zero]
    | succ d z ih =>
      have hd := hk.along hl z (by omega)
      exact (ih hd).trans (step (Diag.along_succ hd hl) ((along_total _ _).trans e))
  rcases le_total i.1 j.1 with l|l
  · rw [← along_eq h]
    exact forward hi rfl (by rwa [along_eq h]) (sub_nonneg.mpr l)
  · rw [← along_eq h.symm]
    exact (forward hj h.symm (by rwa [along_eq h.symm]) (sub_nonneg.mpr l)).symm

lemma along_same₂ {Z : Sort*} (f : ℤ × ℤ → ℤ × ℤ → Z)
    (step : ∀ ⦃i i' j j'⦄, Diag N i i' → Diag N j j' → f i j = f i' j')
    (hi : In N i) (hj : In N j) {d : ℤ}
    (gi : In N (along i d)) (gj : In N (along j d)) :
    f i j = f (along i d) (along j d) := by
  have forward {i j d} (hi : In N i) (hj : In N j) (gi : In N (along i d)) (gj : In N (along j d))
      (le : 0 ≤ d) : f i j = f (along i d) (along j d) := by
    induction d, le using Int.leInduction with
    | base => rw [along_zero, along_zero]
    | succ d z ih =>
      have si := hi.along gi z (by omega)
      have sj := hj.along gj z (by omega)
      exact (ih si sj).trans (step (Diag.along_succ si gi) (Diag.along_succ sj gj))
  rcases le_total 0 d with h|h
  · exact forward hi hj gi gj h
  · specialize forward (d := -d) gi gj
    simp only [← along_add, add_neg_cancel, along_zero] at forward
    exact (forward hi hj (neg_nonneg.mpr h)).symm

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {K : LogScale B.U} {t : Therm}
variable {P : PairGauge} {speed : ℕ → ℝ} {W : Square B t}

section

variable [Arena.Facts]

def Rises (W : Square B t) (N : ℕ) :=
  ∀ ⦃i j⦄, In N i → In N j → i ⋖ j → ∃ positive, Step positive (W.node i) (W.node j)

lemma Core.rises (g : Core P K N speed W) : Rises W N := by
  intro i j hi hj h
  rcases cover_iff.mp h with h | h
  · exact ⟨_, g.right hi hj h⟩
  · exact ⟨_, g.up hi hj h⟩

lemma Rises.mono (s : Rises W N) (hi : In N i) (hj : In N j) (h : i ≤ j) :
    W.node i ≤ W.node j :=
  rise hi (fun j => W.node i ≤ W.node j) le_rfl
    (fun _ _ a b _ e z => z.trans (s a b e).choose_spec.le) hj h

lemma Core.mono (g : Core P K N speed W) (hi : In N i) (hj : In N j) (h : i ≤ j) :
    W.node i ≤ W.node j := g.rises.mono hi hj h

lemma Core.between (g : Core P K N speed W) (hi : In N i) :
    W.node i ∈ Set.Icc (W.node (bottom N)) (W.node (top N)) :=
  ⟨g.mono (in_bottom _) hi hi.lower, g.mono hi (in_top _) hi.upper⟩

lemma Rises.length_sub (s : Rises W N) (hi : In N i) (hj : In N j) :
    (W.node i).length - (W.node j).length =
      algebraMap ℝ _ (t.width * (total i - (total j : ℝ))) := by
  have one {j} (hj : In N j) :
      (W.node j).length - (W.node (bottom N)).length =
        algebraMap ℝ _ (t.width * (total j - (total (bottom N) : ℝ))) := by
    refine rise (in_bottom N) (fun j =>
      (W.node j).length - (W.node (bottom N)).length =
        algebraMap ℝ _ (t.width * (total j - (total (bottom N) : ℝ)))) (by simp) ?_ hj hj.lower
    intro k l a b _ e z
    rw [← sub_add_sub_cancel (W.node l).length (W.node k).length, z, (s a b e).choose_spec.length,
      total_cover e, ← map_add, Int.cast_add, Int.cast_one]
    congr 1
    ring
  rw [← sub_sub_sub_cancel_right (W.node i).length (W.node j).length (W.node (bottom N)).length,
    one hi, one hj, ← map_sub, ← mul_sub, sub_sub_sub_cancel_right]

lemma Core.length_sub (g : Core P K N speed W) (hi : In N i) (hj : In N j) :
    (W.node i).length - (W.node j).length =
      algebraMap ℝ _ (t.width * (total i - (total j : ℝ))) :=
  g.rises.length_sub hi hj

lemma Built.transport_along (g : Built P K N speed W) (hi : In N i) (hj : In N j)
    {d} (gi : In N (along i d)) (gj : In N (along j d))
    (z : α → ℝ) (hz : ∃ C, ∀ᶠ k in B.U, |z k| ≤ C * K.height k) :
    ((W.node i).dial z).D (W.node j) =
      ((W.node (along i d)).dial z).D (W.node (along j d)) :=
  along_same₂ (fun i j => ((W.node i).dial z).D (W.node j))
    (fun _ _ _ _ h h' => g.transport h h' z hz) hi hj gi gj

end

section

variable [FullBand.Core] [B.VanishingBatch]

lemma Rises.saturated (s : Rises W N) (hi : In N i) (hj : In N j) (h : i ≤ j) :
    (W.node i).Saturated (W.node j) :=
  rise hi (fun j => (W.node i).Saturated (W.node j)) (.refl _)
    (fun _ _ a b _ e z => z.trans (s a b e).choose_spec.saturated) hj h

lemma Rises.isLocal (s : Rises W N) (hi : In N i) (hj : In N j) :
    (W.node i).Local (W.node j) :=
  (s.saturated hi (in_top N) hi.upper).finite.trans (s.saturated hj (in_top N) hj.upper).finite.symm

namespace Core

variable (g : Core P K N speed W)
include g

lemma shows (hi : In N i) : (W.raw i).Shows (W.node i) := (g.good hi).shows

lemma maxwell (hi : In N i) : (W.node i).Maxwell := (g.good hi).obj_maxwell

lemma saturated (hi : In N i) (hj : In N j) (h : i ≤ j) :
    (W.node i).Saturated (W.node j) := g.rises.saturated hi hj h

lemma isLocal (hi : In N i) (hj : In N j) : (W.node i).Local (W.node j) :=
  g.rises.isLocal hi hj

lemma D (hi : In N i) (hj : In N j) :
    (W.node i).D (W.node j) = algebraMap ℝ _
      (t.width * (max (i.1 - (j.1 : ℝ)) 0 + max (i.2 - (j.2 : ℝ)) 0)) := by
  rw [FullBand.D_via_inf, g.meet hi hj, g.length_sub hi (hi.inf hj)]
  simp only [total, Prod.fst_inf, Prod.snd_inf, Int.cast_add, Int.cast_min]
  rw [add_sub_add_comm]
  simp [sub_inf, max_comm]

lemma node_le_node (hi : In N i) (hj : In N j) : W.node i ≤ W.node j ↔ i ≤ j := by
  rw [FullBand.le_iff, g.D hi hj]
  simp [-map_mul, -map_add, g.width.ne',
    add_eq_zero_iff_of_nonneg (le_max_right _ _) (le_max_right _ _), Prod.le_def]

lemma node_eq_node (hi : In N i) (hj : In N j) : W.node i = W.node j ↔ i = j := by
  rw [le_antisymm_iff, g.node_le_node hi hj, g.node_le_node hj hi, ← le_antisymm_iff]

lemma sq (hi : In N i) (hj : In N j) :
    (W.node i).sq (W.node j) = algebraMap ℝ _
      (t.width ^ 2 * (|i.1 - (j.1 : ℝ)| + |i.2 - (j.2 : ℝ)|)) := by
  rw [← FullBand.sq_diagonal, g.meet hi hj, g.join hi hj,
    (g.saturated (hi.inf hj) (hi.sup hj) inf_le_sup).sq, g.length_sub (hi.sup hj) (hi.inf hj),
    ← map_mul, ← mul_assoc, ← pow_two]
  simp only [total, Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup, Int.cast_add,
    Int.cast_max, Int.cast_min]
  rw [add_sub_add_comm, max_sub_min_eq_abs, max_sub_min_eq_abs]
  simp only [abs_sub_comm]

lemma D_diag (h : Diag N i j) :
    (W.node i).D (W.node j) = algebraMap ℝ _ t.width := by
  rw [g.D h.left h.right, h.eq]; simp

lemma D_diag' (h : Diag N i j) :
    (W.node j).D (W.node i) = algebraMap ℝ _ t.width := by
  rw [g.D h.right h.left, h.eq]; simp

lemma sq_diag (h : Diag N i j) :
    (W.node i).sq (W.node j) = algebraMap ℝ _ (2 * t.width ^ 2) := by
  rw [g.sq h.left h.right, h.eq]; simp [mul_comm, ← one_add_one_eq_two]

omit [B.VanishingBatch] in
lemma speed_pair (hi : In N i) (hj : In N j) :
    ((W.raw i).asPair (W.raw j)).Speed K (speed 2) := by
  have h := g.rate (pick i j) (by rintro (_|_) <;> assumption)
  rw [BandFamily.asPair_eq]
  rwa [show (fun k => W.raw (pick i j k)) = pick (W.raw i) (W.raw j) from funext (by rintro (_|_) <;> rfl),
    show Nat.card Bool = 2 by simp] at h

end Core

end

omit [Digit] in
lemma radius_nonneg (N) : 0 ≤ radius N := by unfold radius; positivity

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
