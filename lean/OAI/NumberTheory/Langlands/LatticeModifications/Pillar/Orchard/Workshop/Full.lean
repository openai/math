module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Full cube via tie directions
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard
open Cube

variable {σ τ : Type} {O : Orchard σ} {P : Orchard τ}
namespace Workshop
variable {W : Workshop O} {V : Workshop P} {n : ℕ}

/-- Charges on horizontal increments present in vertex s. -/
def load {A : Type*} [AddCommMonoid A] (s : Vtx n) (f : Fin n → A) : A :=
  ∑ i, if s i then f i else 0

lemma load_const {A : Type*} [AddCommMonoid A] (s : Vtx n) (a : A) :
    load s (fun _ => a) = level s • a := by
  rw [level, load, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

lemma load_step {A : Type*} [AddCommGroup A] {s t : Vtx n} {j}
    (h : Cube.Step s t j) (f : Fin n → A) :
    load t f = load s f + f j := by
  have e : load s f = -f j + load t f :=
    h.sum (fun k b => if b then f k else 0) _ (by simp)
  rw [e]
  abel

lemma load_mono {a : O.Fee} {f : Fin n → O.Fee}
    (h : ∀ j, a ≤ f j) (s : Vtx n) :
    level s • a ≤ load s f := by
  rw [← load_const]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact h j
  · exact le_rfl

lemma load_bound {a b : O.Fee} {f : Fin n → O.Fee}
    (hb : 0 ≤ b) (h : ∀ j, f j ≤ a + b) (s : Vtx n) :
    load s f ≤ level s • a + n • b := by
  calc
    _ ≤ load s (fun _ => a + b) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact h j
      · exact le_rfl
    _ ≤ _ := by
      rw [load_const, smul_add]
      exact add_le_add le_rfl (nsmul_le_nsmul_left hb (by
        have := level_add_codim s
        omega))

lemma load_weak (sO : O.Sound) {x : σ → ℝ} {f : Fin n → O.Fee}
    (h : ∀ j, O.weak x (f j)) (s : Vtx n) :
    O.weak (level s • x) (load s f) := by
  rw [← load_const, load, load]
  suffices ∀ u : Finset (Fin n),
      O.weak (∑ j ∈ u, if s j then x else 0) (∑ j ∈ u, if s j then f j else 0)
      from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using sO.weak_zero
  | @insert j u hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    refine sO.weak_add ?_ ih
    split
    · exact h j
    · exact sO.weak_zero

private structure Wave (V : Workshop P) (src : WithTop ℝ) (e : P.Note)
    (n : ℕ) (δ : ℝ) where
  f : Fin n → P.Fee
  g : Fin n → P.Fee
  up : ∀ j, P.Up src e ⟨e.x, f j⟩
  close : ∀ j, f j ≤ addC e.a δ
  gate : ∀ j, V.gate (g j)
  quiet : ∀ j, V.quiet (g j) e.x (f j)
  cover : ∀ s, ∃ j, 0 < g j s

private lemma wave_nonempty (r : V.Ready) {src e}
    (p : P.Plays src e) (dn : P.dim < n) {δ : ℝ} (hd : 0 < δ) :
    Nonempty (Wave V src e n δ) := by
  obtain ⟨a, _, ha, hot, hi, low, _⟩ :=
    p.live.to_hot r.toSound p.below (half_pos hd)
  obtain ⟨t, ht, ht'⟩ := ha.slack
  obtain ⟨c, hc, g, rich⟩ := r.rich_of_hot hot
  let η := min t (δ/2)
  obtain ⟨F⟩ := r.polish g rich hc
    (div_pos (lt_min ht (half_pos hd) : 0 < η) hc) dn
  have close j : F.fee j ≤ addC a η := (F.bound j).trans (fun s => by
    change a s + η/c*c ≤ a s + η
    rw [div_mul_cancel₀ _ hc.ne'])
  refine ⟨⟨F.fee, F.g, ?_, ?_, F.gate, F.quiet, fun _ => F.cover _ le_rfl⟩⟩
  · intro j
    have h := hi.trans (F.le j)
    exact ⟨rfl, h,
      ⟨⟨p.live.wide, p.live.valid.up (r.mem (F.weak j)) h, F.weak j⟩,
        ht'.mono ((close j).trans (addC_mono le_rfl (min_le_left _ _)))⟩⟩
  · intro j
    calc
      _ ≤ addC a η := close j
      _ ≤ addC (addC e.a (δ/2)) (δ/2) := addC_mono low (min_le_right _ _)
      _ = _ := by rw [← addC_add, add_halves]

theorem mixable (w : W.Ready) (v : V.Ready) {R : P.Road O}
    (acc : W.Accepts V R) : R.Mixable where
  toGood := acc.toGood
  pairable {cap src n H y b e} hH dn live plays fits := by
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt dn
    refine pairable W R cap src H 0
      (fun s : Vtx n => y + level s • R.w e.x)
      (fun s => b + level s • R.pull e.a)
      (fun _ => some e) w hH hn ?_ ?_ ?_ ?_
    · exact fun _ _ => acc.toGood.live_nat w.toSound live plays.live _
    · intro s _
      exact fits _ (by have := level_add_codim s; omega)
    · intro s t j h _
      rw [h.edge.level, succ_nsmul, succ_nsmul]
      exact ⟨(add_assoc ..).symm, by rw [← add_assoc, add_sub_cancel_left]⟩
    intro ε hε
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hd := div_pos hε hn'
    obtain ⟨F⟩ := wave_nonempty v plays dn hd
    let f j := R.pull (F.f j)
    refine ⟨⟨fun s => b + load s f, fun j => some ⟨e.x, F.f j⟩, fun j => R.pull (F.g j),
      fun j => acc.gate (F.gate j),
      fun s => F.cover (R.site s),
      F.up, ?_, ?_, ?_⟩⟩
    · intro s _
      constructor
      · exact add_le_add le_rfl (load_mono (fun j => R.monotone (F.up j).le) s)
      · have small : 0 ≤ bead O (ε/n) := fun _ => hd.le
        have bound j : f j ≤ R.pull e.a + bead O (ε/n) := R.monotone (F.close j)
        refine (add_le_add le_rfl (load_bound small bound s)).trans ?_
        rw [← add_assoc]
        intro x
        change _ + (n • (ε/n)) ≤ _ + ε
        refine add_le_add le_rfl ?_
        rw [nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']
    · intro s _
      exact w.weak_add live.weak
        (load_weak w.toSound (fun j => acc.weak (F.up j).plays.live.weak) s)
    · intro s t j h _
      rw [h.edge.level, succ_nsmul, load_step h, ← add_assoc, ← add_assoc,
        add_sub_cancel_left, add_sub_cancel_left]
      exact ⟨⟨rfl, add_sub_cancel_left ..⟩, acc.quiet (F.gate j) (F.quiet j), by simp⟩

end Workshop
end Orchard
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
