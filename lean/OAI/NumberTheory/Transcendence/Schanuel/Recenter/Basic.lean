module
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Recentering

Recentering transfers configurations to a common register system.
The transfer respects bounds in every interval [0,T].
-/
@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Broadcast CAT Circuit
open scoped unitInterval

structure Recenter (B : Broadcast) (A : StateSpace) where
  send {X : Type} [Alphabet X] [AddCommGroup X] : A X → B.Late (B.young X)
  dist_send {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (send x) (send y) = dist x y
  send_pack {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    send (x ⊠ y) = run (B.youngZip X Y) (send x ⊠ send y)
  send_anchor (X : Type) [Alphabet X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    send (A.anchor X t) = B.still (B.ghz X 0 t)
  send_wCenter {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} (f : C(Circle, A X)) (hf : ∀ z, Caps 0 T (f z))
      (g : C(Circle, B.Late (B.young X))) (hg : ∀ z, send (f z) = g z) :
    send (wCenter f) = wCenter g
  run_estimate {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) (f : X ≃ Y) :
    dist (run (B.youngPerm f) (send x)) (send y) ≤
      dist (run f x) y + 2*T*√(width ↥(Set.range fun p : X × X => f (p.1+p.2)-f p.1-f p.2))

/-- Assembly node. -/
class Recenter.Laws : Prop where
  supplies {B : Broadcast} {A : StateSpace} (m : B.LimitEmbedding A) : Nonempty (Recenter B A)

variable {B : Broadcast} {A : StateSpace}

def Broadcast.LimitEmbedding.recenter [Recenter.Laws] (m : B.LimitEmbedding A) : Recenter B A :=
  (Recenter.Laws.supplies m).some

namespace Recenter

variable (R : Recenter B A)
  {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y] {T : ℝ}

theorem continuousOn_send (T : ℝ) : ContinuousOn R.send {x : A X | Caps 0 T x} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Isometry.continuous
  exact Isometry.of_dist_eq fun x y => R.dist_send x.property y.property

theorem send_run [StateSpace.Facts] {x : A X} (hx : Caps 0 T x) (e : X ≃+ Y) :
    R.send (run e.toEquiv x) = run (B.youngPerm e.toEquiv) (R.send x) := by
  have h := R.run_estimate hx (hx.run e) e.toEquiv
  apply Eq.symm
  simpa [map_add, width, sub_sub, Set.range_const] using h

theorem send_chord [StateSpace.Facts] {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) (t : I) :
    R.send (chord x y t) = chord (R.send x) (R.send y) t := by
  apply eq_chord
  · rw [R.dist_send hx hy, R.dist_send (hx.chord hy t) hx, dist_chord_left]
  · rw [R.dist_send hx hy, R.dist_send (hx.chord hy t) hy, dist_chord_right]

theorem wholo_send {s : Set ℂ} {f : ℂ → A X} (hf : WHolo f s)
    (hc : ∀ z ∈ s, Caps 0 T (f z)) : WHolo (fun z => R.send (f z)) s where
  continuousOn := (R.continuousOn_send T).comp hf.continuousOn fun z hz => hc z hz
  center φ hφ hs u hu := by
    have hcirc (z : Circle) : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    let l : C(Circle, A X) := ⟨fun z => f (φ z),
      (hf.continuousOn.comp hφ.1 hs).comp_continuous continuous_subtype_val hcirc⟩
    rw [← hf.center φ hφ hs l (fun _ => rfl),
      R.send_wCenter l (fun z => hc _ (hs (hcirc z))) u (fun z => (hu z).symm)]

end Recenter
end OAI.NumberTheory.Transcendence.Schanuel
