module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate

import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Comparing payments to sparse bills
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {B : ∀ i, (g i).N} {p : Crate U g S B}

namespace Crate

open Combinatorics.Langlands

lemma cash_pos (p : Crate U g S B) (i) : 0 < p.cash i :=
  mul_pos (p.stall i).width_pos (p.stall i).unit_pos

variable {a b : S → ℝ} {E F : Plate g B}

lemma bill_anti (h : a ≤ b) (i) (x) :
    (p.stall i).bill b x ≤ (p.stall i).bill a x :=
  sup_le_sup_left (Depths.D_anti
    (mul_le_mul_of_nonneg_left (h _) (p.stall i).width_pos.le) _) _

lemma Pays.anti (h : p.Pays a E) (hb : b ≤ a) : p.Pays b E := by
  intro n ε hε
  filter_upwards [h n ε hε] with i hi x hx
  exact (gap_anti_right (bill_anti hb i x) _).trans (hi x hx)

lemma Pays.mono (h : p.Pays a E) (hle : ∀ᶠ i in U.f, F i ≤ E i) : p.Pays a F := by
  intro n ε hε
  filter_upwards [h n ε hε, hle] with i hi hle x hx
  exact (gap_mono_left hle _).trans (hi x hx)

lemma Pays.sup (h : p.Pays a E) (k : p.Pays a F) : p.Pays a (E ⊔ F) := by
  intro n ε hε
  filter_upwards [h n _ (half_pos hε), k n _ (half_pos hε)] with i hi ki x hx
  exact (gap_sup₂_left _ _ _).trans ((add_le_add (hi x hx) (ki x hx)).trans (by
    rw [← add_mul, add_halves]))

lemma pays_cover {J : Type*} [Fintype J] (F : J → Plate g B)
    (b : J → S → ℝ) (h : ∀ j, p.Pays (b j) (F j))
    (le : ∀ s, ∃ j, a s ≤ b j s) :
    p.Pays a (fun i => Finset.univ.inf fun j => F j i) := by
  intro n ε hε
  filter_upwards [eventually_all.2 (fun j => h j n ε hε)] with i hi x hx
  obtain ⟨j,hj⟩ := le ((p.stall i).tag x)
  suffices hb : (p.stall i).bill (b j) x ≤ (p.stall i).bill a x from
    le_trans (gap_mono_left (Finset.inf_le (Finset.mem_univ j)) _)
      ((gap_anti_right hb _).trans (hi j x hx))
  exact sup_le_sup_left (Depths.D_anti
    (mul_le_mul_of_nonneg_left hj (p.stall i).width_pos.le) _) _

/-- Normalized colength. -/
def cost (p : Crate U g S B) (E : Plate g B) (i : I) : ℝ :=
  gap ⊤ (E i) / p.cash i

lemma cost_nonneg (i) : 0 ≤ p.cost E i :=
  div_nonneg (gap_nonneg ..) (p.cash_pos i).le

lemma below_iff :
    p.Below E F ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, gap (E i) (F i) / p.cash i ≤ ε := by
  constructor
  · intro h ε hε
    exact h.eventually (ge_mem_nhds hε)
  · intro h
    apply tendsto_order.2
    refine ⟨fun b hb => Eventually.of_forall fun i =>
      hb.trans_le (div_nonneg (gap_nonneg ..) (p.cash_pos i).le), ?_⟩
    intro b hb
    filter_upwards [h _ (half_pos hb)] with i hi
    exact hi.trans_lt (half_lt_self hb)

lemma Below.cost (h : p.Below E F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U.f, p.cost F i ≤ p.cost E i + ε := by
  filter_upwards [below_iff.mp h ε hε] with i hi
  exact le_trans (div_le_div_of_nonneg_right (gap_triangle ⊤ (E i) (F i))
    (p.cash_pos i).le) (by rw [add_div]; exact add_le_add le_rfl hi)

lemma Below.of_eventually (h : ∀ᶠ i in U.f, E i ≤ F i) : p.Below E F := by
  rw [below_iff]
  intro ε hε
  filter_upwards [h] with i hi
  rw [gap_eq_zero.mpr hi, zero_div]
  exact hε.le

lemma Below.trans {G : Plate g B} (h : p.Below E F) (k : p.Below F G) :
    p.Below E G := by
  have h' := Tendsto.add h k
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun i => div_nonneg (gap_nonneg ..) (p.cash_pos i).le) ?_
  intro i
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) (p.cash_pos i).le

namespace Sparse

/-- Upper estimate at the fee. -/
def Bound (p : Crate U g S B) (a : S → ℝ) (x : ℝ) : Prop :=
  ∀ l, Valid p l → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, p.cost (meet p l a) i ≤ x + ε

/-- Lower estimate. -/
def Reaches (p : Crate U g S B) (a : S → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l, Valid p l ∧ ∀ᶠ i in U.f, x - ε ≤ p.cost (meet p l a) i

variable {l : List p}

lemma small (v : Valid p l) (h : p.Pays a E) : p.Below E (meet p l a) := by
  obtain ⟨n,C,hC⟩ := v
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [below_iff]
  intro ε hε
  filter_upwards [hC, h n _ (div_pos hε hD)] with i hi h
  rw [div_le_iff₀ (p.cash_pos i)]
  let q := p.stall i
  let δ := ε / D * (q.width * q.mass)
  have hs (t : Finset q.Pose) (ht : t ⊆ l i) :
      gap (E i) (t.inf (q.bill a)) ≤ t.card * δ := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hnot ih =>
      rw [Finset.inf_insert, Finset.card_insert_of_notMem hnot, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm]
      obtain ⟨hx,ht⟩ := Finset.insert_subset_iff.mp ht
      exact (gap_inf₂_right ..).trans (add_le_add (h x (hi.1 x hx)) (ih ht))
  apply (hs _ (by exact fun _ hx => hx)).trans
  dsimp [δ]
  calc
    _ = ε / D * q.width * ((l i).card * q.mass) := by ring
    _ ≤ ε / D * q.width * (D * q.unit) :=
      mul_le_mul_of_nonneg_left
        (hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) q.unit_pos.le))
        (mul_nonneg (div_nonneg hε.le hD.le) q.width_pos.le)
    _ = ε * p.cash i := by
      change _ = ε * (q.width * q.unit)
      rw [← mul_assoc, mul_right_comm (ε / D), div_mul_cancel₀ _ hD.ne', mul_assoc]

lemma reaches_lower (h : p.Pays a E) {x : ℝ} (r : Reaches p a x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in U.f, x - ε ≤ p.cost E i := by
  obtain ⟨l,v,k⟩ := r _ (half_pos hε)
  filter_upwards [k, (small v h).cost (half_pos hε)] with i hi ki
  linarith

lemma bound_of_pays (h : p.Pays a E) {x : ℝ}
    (c : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, p.cost E i ≤ x + ε) :
    Bound p a x := by
  intro l v ε hε
  filter_upwards [c _ (half_pos hε), (small v h).cost (half_pos hε)] with i hi ki
  linarith

lemma bound_of_healthy (hp : p.Healthy) (ha : p.Room a) :
    ∃ x, Bound p a x := by
  obtain ⟨-,t,ht,ha⟩ := ha
  obtain ⟨E,he,x,hx⟩ := hp.solvent t ht
  refine ⟨x, bound_of_pays (he.anti ha) ?_⟩
  intro ε hε
  filter_upwards [hx] with i hi
  exact ((div_le_iff₀ (p.cash_pos i)).mpr hi).trans (le_add_of_nonneg_right hε.le)

lemma bound_nonneg {x} (h : Bound p a x) : 0 ≤ x := by
  have hv : Valid p (fun _ => ∅) := ⟨0,0, Eventually.of_forall fun _ => by simp⟩
  by_contra! hx
  obtain ⟨i,hi⟩ := (h _ hv _ (half_pos (neg_pos.mpr hx))).exists
  linarith [le_trans (cost_nonneg _) hi]

lemma bound_reaches (h : ∃ x, Bound p a x) :
    ∃ x, Bound p a x ∧ Reaches p a x := by
  let s := {x | Bound p a x}
  have hb : BddBelow s := ⟨0,fun _ => bound_nonneg⟩
  refine ⟨sInf s, ?_, ?_⟩
  · intro l v ε hε
    have k : sInf s < sInf s + ε/2 := by linarith
    obtain ⟨y,hy,ky⟩ := exists_lt_of_csInf_lt (s := s) h k
    filter_upwards [hy l v _ (half_pos hε)] with i hi
    linarith
  · intro ε hε
    by_contra! hh
    have hb' : Bound p a (sInf s - ε) := by
      intro l v δ hδ
      filter_upwards [hh l v] with i hi
      linarith
    linarith [csInf_le hb hb']

end Sparse

lemma Pays.full {x : ℝ} (h : p.Pays a E) (r : Sparse.Reaches p a x)
    (c : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, p.cost E i ≤ x + ε) :
    p.Full a E := by
  refine ⟨h,fun F k => below_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [c _ (half_pos hε),
    Sparse.reaches_lower (k.sup h) r (half_pos hε)] with i hi ki
  have eq : gap (F i) (E i) / p.cash i =
      p.cost E i - p.cost (F ⊔ E) i := by
    unfold cost
    rw [← sub_div, gap_eq]
    simp only [gap, top_inf_eq, Pi.sup_apply]
    ring
  rw [eq]
  linarith

lemma Full.price {x : ℝ} (h : p.Full a E) (c : Tendsto (p.cost E) U.f (𝓝 x)) :
    p.Price a x := by
  intro F k
  change Tendsto (p.cost F) _ _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [c.eventually (lt_mem_nhds (show (b+x)/2<x by linarith)),
      (h.spans F k.pays).cost (half_pos (sub_pos.mpr hb))] with i hi ki
    linarith
  · intro b hb
    filter_upwards [c.eventually (gt_mem_nhds (show x<(b+x)/2 by linarith)),
      (k.spans E h.pays).cost (half_pos (sub_pos.mpr hb))] with i hi ki
    linarith

lemma Price.bound {x : ℝ} (h : p.Price a x) (f : p.Full a E) :
    Sparse.Bound p a x := by
  have c : Tendsto (p.cost E) U.f (𝓝 x) := h E f
  apply Sparse.bound_of_pays f.pays
  intro ε hε
  exact c.eventually (ge_mem_nhds (by linarith : x < x + ε))

lemma Price.value {x : ℝ} (h : p.Price a x) (f : p.Full a E) :
    p.value a = x := by
  classical
  have v : ∃ x, p.Price a x := ⟨x,h⟩
  rw [Crate.value, dite_eq_left v]
  exact tendsto_nhds_unique (v.choose_spec E f) (h E f)

end Crate

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
