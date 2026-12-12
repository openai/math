module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Global recentering — API

*Arithmetic estimates* H2. `Glow.ShiftCharges` records exact preservation of hole costs
for `Glow.record`; `Glow.Stream` is the richer API of a recenter
contraction on all states at any chosen cap width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Glow
open Arena SurfaceEnergy SurfaceMetric
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal

variable [Digit] {A : Arena}

structure ShiftCharges (G : Glow A) : Prop where
  old (X : Type) [Alphabet X] : PureSpace (A X)
  young (X : Type) [Alphabet X] : PureSpace (G X)
  fee_record {X : Type} [Alphabet X] [AddCommGroup X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (h : Legal P)
    (a : ι → A X) {T : ℝ} (hT : 0 ≤ T) (ha : ∀ i, Caps 0 T (a i)) :
    fee P (fun i => G.record (a i)) = fee P a

structure Stream (G : Glow A) where
  fisc : G.ShiftCharges
  send {X : Type} [Alphabet X] [AddCommGroup X] (T : ℝ≥0) (x : A X) : G X
  contr {X : Type} [Alphabet X] [AddCommGroup X] (T : ℝ≥0) (x y : A X) :
    dist (send T x) (send T y) ≤ dist x y
  eq_record {X : Type} [Alphabet X] [AddCommGroup X] {T : ℝ≥0} {x : A X}
    (h : Caps 0 T x) : send T x = G.record x
  send_pack {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (T : ℝ≥0) (x : A X) (y : A Y) : send T (x ⊠ y) = send T x ⊠ send T y
  send_run {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (T : ℝ≥0) (x : A X) :
    send T (run e.toEquiv x) = run e.toEquiv (send T x)
  estimate {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃ Y) {x : A X} {y : A Y} (hx : Lower 0 x) (hy : Lower 0 y) (T : ℝ≥0) :
    dist (run e (send T x)) (send T y) ≤ dist (run e x) y + carryCost e T
  fee_send_le {X : Type} [Alphabet X] [AddCommGroup X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (h : Legal P) (T : ℝ≥0) (a : ι → A X) :
    fee P (fun i => send T (a i)) ≤ fee P a

namespace Stream

variable {G : Glow A} (w : G.Stream) {X Y L H : Type}
    [Alphabet X] [Alphabet Y] [Alphabet L] [Alphabet H]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup L] [AddCommGroup H]
    {T : ℝ≥0}

theorem dist_send {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (w.send T x) (w.send T y) = dist x y := by
  rw [w.eq_record hx, w.eq_record hy, G.dist_record hx hy]

variable [Arena.Facts]

theorem send_anchor {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) :
    w.send T (A.anchor X t) = G.tile X t := by
  rw [w.eq_record (caps_anchor A ht hu), G.record_anchor X ht]

theorem send_step (e : X ≃ L × H) {l h : ℝ}
    (ll : 0 ≤ l) (lu : l ≤ T) (hl : 0 ≤ h) (hu : h ≤ T) :
    dist (w.send T (run e.symm (A.anchor L l ⊠ A.anchor H h))) (G.bilevel e l h)
      ≤ carryCost e T := by
  have cl : Caps 0 T (A.anchor L l) := caps_anchor A ll lu
  have ch : Caps 0 T (A.anchor H h) := caps_anchor A hl hu
  have hc : Lower 0 (A.anchor L l ⊠ A.anchor H h) := (cl.pack ch).lower
  have inv : e.symm = (invG e : L × H ⇝ X) := rfl
  have a := w.estimate e (hc.run e.symm) hc T
  rw [w.send_pack, w.send_anchor ll lu, w.send_anchor hl hu, inv, run_inv', dist_self,
    zero_add] at a
  rw [bilevel, ← dist_run e, inv, run_inv']
  exact a

end Stream
end OAI.NumberTheory.Transcendence.PeriodBounds.Glow
