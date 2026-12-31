module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism.Bars

/-! Spot readings on prisms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

structure Iris {Ω : A} {μ : A → ℝ} (s : Scope μ Ω) where
  k : s.R.Pick
  c : Clock
  j : ℚ
  q : ℕ → Grid
  grid : c.Timed j q

namespace Iris

variable {s : Scope μ Ω} (w : Iris s)

abbrev lens (g : PIT.Fog I) := s.lens w.k g

/-- Constant behind the lens. -/
abbrev object (X : g.world) := (w.lens g).obj (fun _ => X)

abbrev map {X Y : g.world} (f : Mor X Y) : Mor (w.object X) (w.object Y) :=
  (w.lens g).map (fun _ => f)

abbrev cut {X : g.world} (S : s.R.T → Sb X) := (w.lens g).cut S

abbrev τ (d : Dial g) (x : ℝ) (X) := w.map (d.τ x X)

variable (p : Prism A d)

abbrev main := w.cut (fun _ => p.m)

abbrev shape (x : ℝ) (t) :=
  p.edge w.c w.j (s.mask w.k t) t.1 x

abbrev leaf (x : ℝ) := w.cut (fun t => d.get (w.shape p x t))

abbrev pane (t) :=
  p.barLat (s.mask w.k t) (w.q t.1) (w.q t.1).n 0

abbrev bar := w.cut (fun t => d.get (w.pane p t))

structure Sounds : Prop extends p.Built where
  plays : p.PickPlays w.c s w.j w.k

lemma pickGap_iff (x : ℝ) :
    p.PickGap s w.q w.k x ↔ s.Faint w.k (w.shape p x) (w.pane p) := by
  unfold Prism.PickGap Scope.Faint
  apply tendsto_congr'
  filter_upwards [s.season.eventually w.grid.pins, s.season.eventually w.grid.ask] with t h e
  dsimp only
  rw [h.2,e]
  rfl

namespace Sounds

variable {w p} (h : w.Sounds p) {x y : ℝ}
include h

lemma tape :
    Tape s.R.U.f (fun _ => p.M) (fun t x => w.shape p x t) :=
  let ⟨_,v⟩ := h.plays
  v.toTape

lemma bounded (x) :
    ∀ᶠ t in s.R.U.f, w.shape p x t ≤ BL.base _ :=
  (h.tape.le x).mono fun _ e => e.trans h.le

lemma leaf_main (x) : w.leaf p x ≤ w.main p :=
  s.lens_mono w.k ((h.tape.le x).mono fun _ e => d.get_mono e)

lemma anti (e : x ≤ y) : w.leaf p y ≤ w.leaf p x :=
  s.lens_mono w.k ((h.tape.anti e).mono fun _ k => d.get_mono k)

lemma of_gap (v : p.PickGap s w.q w.k x) : w.leaf p x ≤ w.bar p :=
  ((w.pickGap_iff ..).mp v).le h.flat (h.bounded _)

lemma close (e : x ≤ y) :
    ∀ᶠ t in s.R.U.f, shift (w.shape p x t) (-(y-x)) ≤ w.shape p y t := by
  filter_upwards [h.tape.chop x y e] with t k
  rw [shift_le_iff, neg_neg]
  exact k ▸ inf_le_right

lemma advance (x) (hy : 0 ≤ y) :
    (w.τ d y p.X).push (w.leaf p x) ≤ w.leaf p (x+y) := by
  unfold τ map leaf cut
  rw [← PIT.Fuse.cut_push]
  apply s.lens_mono
  have t := h.close (show x ≤ x+y from le_add_of_nonneg_right hy)
  rw [add_sub_cancel_left] at t
  filter_upwards [t, h.bounded x] with t e b
  rw [← h.flat.get_move_neg hy b]
  exact d.get_mono e

lemma cover (x) (hy : 0 ≤ y) {z} (hz : 0 ≤ z) :
    w.leaf p (x+y) ≤
      (w.τ d y p.X).push (w.leaf p x) ⊔ w.leaf p (x+y+z) := by
  obtain ⟨_,v⟩ := h.plays
  have k : s.Faint w.k (w.shape p (x+y)) (fun t =>
      (w.shape p x t).move (-y) ⊔ w.shape p (x+y+z) t) :=
    v.fill x hy hz
  unfold τ map leaf cut
  rw [← PIT.Fuse.cut_push, ← PIT.Fuse.cut_sup]
  refine (k.le h.flat (h.bounded _)).trans ?_
  apply s.lens_mono
  filter_upwards [h.bounded x] with t e
  have a : (w.shape p x t).move (-y) ≤ BL.base _ :=
    (shift_le _ (neg_nonpos.mpr hy)).trans e
  rw [h.flat.get_sup a, h.flat.get_move_neg hy e]

lemma gap_later (v : p.PickGap s w.q w.k x) (e : x ≤ y) :
    p.PickGap s w.q w.k y := by
  rw [w.pickGap_iff] at v ⊢
  exact Scope.faint_mono v ((h.tape.anti e).mono fun _ le => gap_mono_left le _)

lemma pay (e : x ≤ y)
    (a : w.leaf p x ≤ w.leaf p y ⊔ w.bar p)
    (b : p.PickGap s w.q w.k y) :
    p.PickGap s w.q w.k x := by
  rw [w.pickGap_iff] at b ⊢
  apply Scope.Faint.trans (M := fun t => w.shape p y t ⊔ w.pane p t)
  · apply Scope.faint_of_le h.flat (h.bounded _) (y-x)
      ((h.close e).mono fun _ t => t.trans le_sup_left)
    refine a.trans ?_
    unfold leaf bar cut
    rw [← PIT.Fuse.cut_sup]
    exact s.lens_mono w.k (Eventually.of_forall fun _ =>
      sup_le (d.get_mono le_sup_left) (d.get_mono le_sup_right))
  · refine Scope.faint_mono b (Eventually.of_forall fun _ => ?_)
    rw [gap_eq, sup_assoc, sup_idem, ← gap_eq]

lemma bootstrap {x} (witness : ∃ u, p.PickGap s w.q w.k u)
    (step : ∀ t ≥ x, w.leaf p t ≤ w.leaf p (t+d.W) ⊔ w.bar p) :
    p.PickGap s w.q w.k x := by
  obtain ⟨u,k⟩ := witness
  obtain ⟨m,v⟩ := h.flat.valid.exists_mul (u-x)
  have start := h.gap_later k (show u ≤ x + m*d.W by linarith)
  clear v
  induction m with
  | zero => simpa using start
  | succ m ih =>
    apply ih
    have ge : x ≤ x + m*d.W :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.flat.valid.pos.le)
    apply h.pay (le_add_of_nonneg_right h.flat.valid.pos.le) (step _ ge)
    rwa [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at start

end Sounds
end Iris
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
