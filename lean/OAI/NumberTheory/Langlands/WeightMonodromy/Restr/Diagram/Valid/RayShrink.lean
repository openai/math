module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Slab
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.Restrict
import OAI.NumberTheory.Langlands.RankAdapters

/-!
# Shrinking, interpolation and boost

* Shrink a box (narrow and/or raise its floors). Images of observations
  lie in observations, through the same **absolute** slab-depth;
  with equality if hubs are unchanged.
* Interpolation: uniform depths across masks and slab interpolation
  at the relevant places give full rank if depth cost ≤ degree.
* Boost: lower floors by B and add B to **each** depth schedule.
  The rank rises by at least the nominal gain, if slab interpolation
  holds where B is supported.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid

open Finset Incidence

variable {V A G ι : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable {W : World V A G} {D : Diagram C V A G} (h : D.Valid W)
variable {x y : A → ℝ} {a b : V → ℝ} {w : ℝ}

include h

section shrink

variable (hyx : y ≤ x) (hy : 0 ≤ width y) (hab : a ≤ b)
variable {J : Band G} (hw : 0 ≤ w) (hJ : W.Short J)
include hyx hy hab hw hJ

theorem push_ray_le (v : V) {s t} (hst : a v + s ≤ b v + t) :
    (D.shrink x a y b).push (ray D W x a w J v s) ≤ ray D W y b w J v t := by
  rw [ray, h.test_push _ hyx hy hab le_rfl hw hJ le_rfl]
  apply (h.test_range_mono _ hy _ _ _ le_rfl hst le_rfl).trans
  rw [← h.through_send hy (W.hub_mono v hyx) le_rfl hw le_rfl le_rfl hJ]
  exact Mor.range_seq_le ..

theorem push_ray {v} (hv : W.hub v x = W.hub v y) {s t} (hst : a v + s = b v + t) :
    (D.shrink x a y b).push (ray D W x a w J v s) = ray D W y b w J v t := by
  rw [ray, h.test_push _ hyx hy hab le_rfl hw hJ le_rfl, hv, hst, ray]

theorem push_row_le {s t} (hst : a + s ≤ b + t) :
    (D.shrink x a y b).push (row D W x a w J s) ≤ row D W y b w J t := by
  rw [row, push_sup_finset]
  exact sup_mono_fun fun v _ => h.push_ray_le hyx hy hab hw hJ v (hst v)

theorem push_row (hv : ∀ v, W.hub v x = W.hub v y) {s t} (hst : a + s = b + t) :
    (D.shrink x a y b).push (row D W x a w J s) = row D W y b w J t := by
  rw [row, push_sup_finset]
  exact sup_congr rfl fun v _ => h.push_ray hyx hy hab hw hJ (hv v) (congrFun hst v)

end shrink

variable {s : Finset ι} {J : ι → Band G}

theorem row_interp (hx : 0 ≤ width x) (ha : 0 ≤ W.degree a)
    {t} (ht : 0 ≤ t) (hd : W.dot t ≤ W.degree a)
    (hi : ∀ v, 0 < t v → SlabInject D W x w s J v) :
    rk (s.sup fun i => row D W x a w (J i) t) =
      (∑ i ∈ s, mass w (J i)) * W.dot t := by
  let b := a + t
  have hab : a ≤ b := le_add_of_nonneg_right ht
  have hb : 0 ≤ W.degree b := by
    rwa [W.degree_add, sub_nonneg]
  let E i v := (((D.loc v).emit (W.hub v x) w (J i) x).seg (a v) (b v)).range
  have he : (s.sup fun i => row D W x a w (J i) t) =
      univ.sup fun v => (D.read v x a (a v) (b v)).push (s.sup fun i => E i v) := by
    unfold row
    rw [Finset.sup_comm]
    refine sup_congr rfl fun v _ => ?_
    rw [push_sup_finset]
    exact sup_congr rfl fun _ _ => Mor.range_seq ..
  rw [he]
  refine (h.interp hx hab ha hb (fun v => s.sup fun i => E i v)).trans ?_
  rw [mul_comm, World.dot, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  have e : b v - a v = t v := add_sub_cancel_left ..
  rcases (ht v).eq_or_lt with hz | hp
  · rw [show t v = 0 from hz.symm, mul_zero, zero_mul]
    have l := ((h.basic v).slab hx).len (hab v)
    rw [e, show t v = 0 from hz.symm, zero_mul] at l
    exact le_antisymm (((len C).sb_le _).trans_eq l) ((len C).sb_nonneg _)
  · have l := hi v hp _ _ (hab v)
    rw [e] at l
    exact l

theorem row_boost (hn : ∀ v, 0 < W.n v)
    (hx : 0 ≤ width x) (ha : 0 ≤ W.degree a)
    (hw : 0 ≤ w) (hJ : ∀ i ∈ s, W.Short (J i))
    {B} (hB : 0 ≤ B) (hi : ∀ v, 0 < B v → SlabInject D W x w s J v)
    {b : ι → V → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i) :
    rk (s.sup fun i => row D W x a w (J i) (b i)) + (∑ i ∈ s, mass w (J i)) * W.dot B ≤
      rk (s.sup fun i => row D W x (a - B) w (J i) (b i + B)) := by
  have hl : a - B ≤ a := sub_le_self _ hB
  have he : W.dot B ≤ W.degree (a - B) :=
    (W.degree_sub ..).symm ▸ le_add_of_nonneg_left ha
  have h0 := (W.dot_nonneg hn hB).trans he
  rw [← h.row_interp hx h0 hB he hi, ← le_sub_iff_add_le, ← gap_of_ge]
  · let f := D.shrink x (a - B) x a
    apply le_trans _ (f.gap_push ..)
    have e : f.push (s.sup fun i => row D W x (a - B) w (J i) (b i + B)) =
        s.sup fun i => row D W x a w (J i) (b i) := by
      rw [push_sup_finset]
      exact sup_congr rfl fun i hi =>
        h.push_row le_rfl hx hl hw (hJ _ hi) (fun _ => rfl)
          (by rw [add_comm (b i), ← add_assoc, sub_add_cancel])
    have e0 : f.push (s.sup fun i => row D W x (a - B) w (J i) B) = ⊥ := by
      rw [push_sup_finset]
      exact le_bot_iff.mp (Finset.sup_le fun i hi =>
        (h.push_row_le le_rfl hx hl hw (hJ _ hi) (by rw [sub_add_cancel, add_zero])).trans_eq
          (h.row_zero hx))
    rw [e, e0, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  · exact sup_mono_fun fun i hi => h.row_depth hx (le_add_of_nonneg_left (hb i hi))

/-- Floor translation preserves conditional ranks as well.
In particular the leading contribution of any row depth-schedule. -/
theorem row_gap_translate (hx : 0 ≤ width x) (hab : W.degree a = W.degree b)
    (hw : 0 ≤ w) {I} (hI : W.Short I) (hJ : ∀ i ∈ s, W.Short (J i))
    (r : V → ℝ) (t : ι → V → ℝ) :
    gap (row D W x a w I r) (s.sup fun i => row D W x a w (J i) (t i)) =
    gap (row D W x b w I r) (s.sup fun i => row D W x b w (J i) (t i)) := by
  rw [gap_eq, gap_eq]
  congr 1
  · let K (j : Option s) := j.elim I fun i => J i
    let u (j : Option s) := j.elim r fun i => t i
    let f c j := row D W x c w (K j) (u j)
    have he c : row D W x c w I r ⊔ (s.sup fun i => row D W x c w (J i) (t i)) =
        univ.sup (f c) := by
      refine le_antisymm (_root_.sup_le (le_sup (f := f c) (mem_univ none)) (Finset.sup_le
        (fun i hi => le_sup (f := f c) (mem_univ (some (⟨i, hi⟩ : s)))))) (Finset.sup_le ?_)
      rintro (_ | i) -
      · exact le_sup_left
      · exact le_sup_of_le_right (le_sup (f := fun i => row D W x c w (J i) (t i)) i.property)
    rw [he, he]
    refine h.row_translate hx hab univ (fun _ => w) K u (fun _ _ => hw) ?_
    rintro (_ | i) -
    · exact hI
    · exact hJ i i.property
  · exact h.row_translate hx hab s (fun _ => w) J t (fun _ _ => hw) hJ

/-- Widening with preserved hubs can only increase conditional ranks. -/
theorem gap_rows_widen (hyx : y ≤ x) (hy : 0 ≤ width y)
    (hv : ∀ v, W.hub v x = W.hub v y)
    (hw : 0 ≤ w) (hJ : ∀ i ∈ s, W.Short (J i)) (t u : ι → V → ℝ) :
    gap (s.sup fun i => row D W y a w (J i) (t i)) (s.sup fun i => row D W y a w (J i) (u i)) ≤
    gap (s.sup fun i => row D W x a w (J i) (t i)) (s.sup fun i => row D W x a w (J i) (u i)) := by
  have he (t : ι → V → ℝ) :
      (D.shrink x a y a).push (s.sup fun i => row D W x a w (J i) (t i)) =
      (s.sup fun i => row D W y a w (J i) (t i)) := by
    rw [push_sup_finset]
    exact sup_congr rfl fun i hi => h.push_row hyx hy le_rfl hw (hJ i hi) hv rfl
  rw [← he, ← he]
  exact Mor.gap_push ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid
