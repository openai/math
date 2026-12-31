module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipRiemann
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Annual layer bound and clip

Fix a yaw interval [a,b], deep(t) the shifted layer at depth t, B = deep(b - a).
Set J=K(a)∨B the screen. We bound

* COST#1 gap(V(b),J), entry defect;
* COST#2 gap(V(b)∧B, shift(V(a))), embedding defect (shift by b-a).

Net gain at y between a and b is rank of V(b)∧J∧deep(b - y), minus rank of deep.

* The costs plus total gain increment are bounded above by vertical budget.
* Gain increment from x to y includes shifted K(y) modulo deep(b - x), up to errors:
  shifted K(y) inside V(b) (via V(y)),
  shifted K(y) inside J (via anti-gap K(y)→J).

Riemann squeeze: limit of budget is covered by accumulated increments, so
costs vanish.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac

/-- One year: Horizontal data K, vertical panel V,
shift by the depth corresponding to a yaw difference. -/
structure Tile {C : Ac.{0}} [Abel C] (X : C) where
  K : ℚ → Sb X
  V : ℚ → Sb X
  shift : ℚ → Mor X X

namespace Tile

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable (t : Tile X)

def deep (h : ℚ) : Sb X := (t.shift h).push ⊤

def screen (a h : ℚ) : Sb X := t.K a ⊔ t.deep h

def gain (a b x : ℚ) :=
  rk ((t.V b ⊓ t.screen a (b - a)) ⊓ t.deep (b - x)) - rk (t.deep (b - x))

def enter (a b : ℚ) := gap (t.V b) (t.screen a (b - a))

def embed (a b : ℚ) := gap (t.V b ⊓ t.deep (b - a)) ((t.shift (b - a)).push (t.V a))

def drop (a b : ℚ) := gap ((t.shift (b - a)).push (t.V a)) (t.V b)

def subtotal (a b : ℚ) := gap ⊤ (t.V a) - gap ⊤ (t.V b)

theorem upper (a b : ℚ) (zero : t.deep 0 = ⊤) :
    t.enter a b + t.embed a b ≤
      t.subtotal a b + t.drop a b - (t.gain a b b - t.gain a b a) := by
  let F := t.shift (b - a)
  let B := F.push ⊤
  let M := F.push (t.V a)
  let J := t.screen a (b - a)
  let V := t.V b
  have mb : M ≤ B := F.push_mono le_top
  have bj : B ≤ J := le_sup_right
  have pay : gap B M ≤ gap ⊤ (t.V a) := F.gap_push ..
  simp only [gap, inf_of_le_right mb, top_inf_eq] at pay
  have vj : V ⊓ J ⊓ B = V ⊓ B := by rw [inf_assoc, inf_of_le_right bj]
  have meet : V ⊓ B ⊓ M = M ⊓ V := by rw [inf_assoc, inf_of_le_right mb, inf_comm]
  rw [gain, sub_self, zero, inf_top_eq, gain]
  change gap V J + gap (V ⊓ B) M ≤
    gap ⊤ (t.V a) - gap ⊤ V + gap M V -
    (rk (V ⊓ J) - rk (⊤ : Sb X) - (rk (V ⊓ J ⊓ B) - rk B))
  simp only [gap, vj, meet, top_inf_eq]
  linarith

variable {a b x y : ℚ}

def proceeds (a b x y : ℚ) :=
  -gap ⊤ (t.screen y (y - x)) -
    (gap (t.K y) (t.screen a (b - a)) + gap (t.K y) (t.V y) + t.drop y b)

theorem lower
    (deep : t.deep (b - x) ≤ t.deep (b - y))
    (pull : (t.shift (b - y)).pull (t.deep (b - x)) = t.deep (y - x))
    (j : (t.shift (b - y)).push (t.screen a (b - a)) ≤ t.screen a (b - a)) :
    t.proceeds a b x y ≤ t.gain a b y - t.gain a b x := by
  let J := t.screen a (b - a)
  let V := t.V b
  let f := t.shift (b - y)
  let W := f.push (t.K y)
  let H := V ⊓ J ⊓ t.deep (b - y)
  have wh : gap W H ≤ gap W J + gap W V := by
    have le : W ⊓ (V ⊓ J) ≤ t.deep (b - y) := le_trans inf_le_left (f.push_mono le_top)
    have sub := gap_sup_add_gap_inf W W V J
    have sub' := gap_nonneg (W ⊔ W) (V ⊔ J)
    have : gap W H = gap W (V ⊓ J) := by
      unfold H
      rw [gap, gap, ← inf_assoc, inf_of_le_left le]
    rw [this]
    rw [inf_idem] at sub
    linarith
  have wj : gap W J ≤ gap (t.K y) J :=
    (gap_anti_right j _).trans (f.gap_push ..)
  have wv : gap W V ≤ gap (t.K y) (t.V y) + t.drop y b :=
    (gap_triangle ..).trans (add_le_add (f.gap_push ..) le_rfl)
  have gross : gap (t.deep (b - y)) (t.deep (b - x)) = gap ⊤ (t.deep (y - x)) := by
    rw [← pull, ← Mor.gap_gc]
    rfl
  have slice : gap H (t.deep (b - x)) - gap ⊤ (t.deep (y - x)) =
      t.gain a b y - t.gain a b x := by
    unfold H
    rw [← gross, gap, gap, inf_assoc (V ⊓ J), inf_of_le_right deep]
    unfold V J gain
    ring
  have paid : gap W (t.deep (b - x)) - gap ⊤ (t.deep (y - x)) =
      -gap ⊤ (t.screen y (y - x)) := by
    have key : gap W (t.deep (b - x)) = gap (t.K y) (t.deep (y - x)) := by
      rw [← pull, ← Mor.gap_gc]
    rw [key, gap_eq, gap, top_inf_eq, gap, top_inf_eq, screen]
    ring
  rw [← slice, proceeds, ← paid]
  linarith [gap_triangle W H (t.deep (b - x))]

/-- Room for the layer calculations on one interval with witnesses x,y. -/
structure Room (a b x y : ℚ) : Prop where
  zero : t.deep 0 = ⊤
  deep : t.deep (b - x) ≤ t.deep (b - y)
  pull : (t.shift (b - y)).pull (t.deep (b - x)) = t.deep (y - x)
  fixed : (t.shift (b - y)).push (t.screen a (b - a)) ≤ t.screen a (b - a)

end Tile

open Filter Topology

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] {X : ∀ i, C i}
  {u : Filter I} {w : I → ℝ} {a b : ℚ} {f : ℝ → ℝ}

theorem clip (t : ∀ i, Tile (X i))
    (hw : ∀ᶠ i in u, 0 ≤ w i) (ab : a < b) (cf : Continuous f)
    (room : ∀ x y, a ≤ x → x < y → y ≤ b → ∀ᶠ i in u, (t i).Room a b x y)
    (total : Tendsto (fun i => (t i).subtotal a b * w i) u
      (𝓝 (∫ y in (a : ℝ)..b, f y)))
    (rate : ∀ x y, a ≤ x → x < y → y ≤ b →
      Tendsto (fun i => -gap ⊤ ((t i).screen y (y - x)) * w i) u
        (𝓝 ((y - (x : ℝ)) * f y)))
    (dr : ∀ y, a ≤ y → y ≤ b → Tendsto (fun i => (t i).drop y b * w i) u (𝓝 0))
    (anti : ∀ y, a < y → y ≤ b →
      Tendsto (fun i => gap ((t i).K y) ((t i).screen a (b - a)) * w i) u (𝓝 0))
    (one : ∀ y, a < y → y ≤ b →
      Tendsto (fun i => gap ((t i).K y) ((t i).V y) * w i) u (𝓝 0)) :
    Tendsto (fun i => (t i).enter a b * w i) u (𝓝 0) ∧
    Tendsto (fun i => (t i).embed a b * w i) u (𝓝 0) := by
  have p (i) : 0 ≤ (t i).enter a b := gap_nonneg ..
  have q (i) : 0 ≤ (t i).embed a b := gap_nonneg ..
  have h : Tendsto (fun i => ((t i).enter a b + (t i).embed a b) * w i) u (𝓝 0) := by
    refine squeeze ab cf (fun x i => (t i).gain a b x * w i)
      (total := fun i => ((t i).subtotal a b + (t i).drop a b) * w i) ?_ ?_ ?_
    · intro x y ax xy yb
      refine ⟨fun i => (t i).proceeds a b x y * w i, ?_, ?_⟩
      · have ay := lt_of_le_of_lt ax xy
        simpa only [Tile.proceeds, sub_mul, add_mul, add_zero, sub_zero] using
          (rate _ _ ax xy yb).sub (((anti y ay yb).add (one y ay yb)).add (dr y ay.le yb))
      · filter_upwards [room _ _ ax xy yb, hw] with i r hi
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right ((t i).lower r.deep r.pull r.fixed) hi
    · filter_upwards [room a b le_rfl ab le_rfl, hw] with i r hi
      refine ⟨mul_nonneg (add_nonneg (p i) (q i)) hi, ?_⟩
      rw [← sub_mul, ← sub_mul]
      exact mul_le_mul_of_nonneg_right ((t i).upper a b r.zero) hi
    · simpa only [add_mul, add_zero] using total.add (dr a le_rfl ab.le)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (hw.mono fun i hi => mul_nonneg (p i) hi) (hw.mono fun i hi => ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (q i)) hi
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (hw.mono fun i hi => mul_nonneg (q i) hi) (hw.mono fun i hi => ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (p i)) hi

end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
