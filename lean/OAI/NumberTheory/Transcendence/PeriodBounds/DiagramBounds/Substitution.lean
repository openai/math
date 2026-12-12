module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.UniformPreparation

/-! Comparisons through the cooking process (Pot substitution). -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Presentation
open scoped Alphabet unitInterval Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] [Arena.Facts]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S} [∀ i, WSpace (Dome F.C S i)] {P : SeedTable}
  (h : r.Hot)
  {X Y : Type} [Alphabet X] [Alphabet Y]

omit [OperatorBounds] [Stabilize.{1,1}] in
lemma vacant (G : Glow A) {t : ℝ} (ht : 0 ≤ t) : G.tile Unit t = vac (X := G.S) := by
  have w : run rightG (G.tile Unit t ⊠ G.tile Unit t) = G.tile Unit t := by
    rw [← G.tile_prod Unit Unit ht]
    exact G.run_tile (Equiv.prodPUnit Unit) ht
  apply dist_eq_zero.mp
  rw [← dist_pack_left (G.tile Unit t), ← dist_run rightG, w, run_right, dist_self]

variable {p q : Pile}
include h

lemma Hot.idle (g : r.Acts P) (p : Pile) :
    r.Tracks g (.idle p) (vac (X := G.S)) (fun _ => 0) := by
  have u := h.known g p (.tile Unit 0)
  rw [SeedExpr.eval, vacant G (le_max_right ..)] at u
  exact u

namespace Tracks

variable {g : r.Acts P} {a : SeedTree P X p} {x : G X} {e d : r.Cast → ℝ}

lemma splice {b : SeedTree P X q} {y : G X}
    (hx : r.Tracks g a x e) (hy : r.Tracks g b y d) (t : I) :
    r.Tracks g (.splice t a b) (chord x y t) (fun c => e c + d c) := by
  have l := (hx.tensor h (h.idle g q)).perm h (Equiv.prodPUnit X)
  have k := ((h.idle g p).tensor h hy).perm h (Equiv.punitProd X)
  erw [run_right] at l
  erw [run_left] at k
  exact blend h (l.mono fun c => add_le_add le_rfl (hy.nonneg c))
    (k.mono fun c => add_le_add (hx.nonneg c) le_rfl) t

theorem cooked (hx : r.Tracks g a x e) (b : Pot X Y) :
    r.Tracks g (cook a b) (b.eval G x) (fun c => b.form.leaves * e c) := by
  induction b with
  | src => simpa [cook]
  | tile Z t =>
    rw [cook, Pot.eval]
    exact (h.known g .one (.tile Z t)).mono fun c =>
      mul_nonneg (Nat.cast_nonneg _) (hx.nonneg c)
  | perm f _ ih =>
    rw [cook, Pot.eval]
    exact ih.perm h f
  | tensor _ _ ih ij =>
    rw [cook, Pot.eval]
    exact (ih.tensor h ij).mono fun c => by simp [add_mul]
  | seg t _ _ ih ij =>
    rw [cook, Pot.eval]
    exact (ih.splice h ij t).mono fun c => by simp [add_mul]

end Tracks
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders
