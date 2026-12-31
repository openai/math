module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet

/-!
# Evaluating intervals
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.Interval
open Lab

def ratio : Interval → ℂ
  | .scale q => q
  | .wall | .equal => 1

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ} {μ : b.Stamp}

structure Listener (m : Interval) (μ : b.Stamp) : Prop where
  ordinary : m ≠ .wall → μ.Valid
  wall : m = .wall → μ.Calm

lemma listener (t : b.Trusted μ) {m} (h : m ≠ wall) : Listener m μ :=
  ⟨fun _ => t.toValid,fun hm => False.elim (h hm)⟩

lemma listener_wall (h : μ.Calm) : Listener wall μ :=
  ⟨fun hm => False.elim (hm rfl),fun _ => h⟩

lemma Listener.eq {m} (v : Listener m μ) {x s t}
    (hx : b.shelf.Active x)
    (hs : (b.q x).dir.Eligible s) (ht : (b.q x).dir.Eligible t)
    (h : m.hears _ s t) : μ x s = m.ratio * μ x t := by
  cases m with
  | wall => rw [(v.wall rfl).cong hx hs ht h, ratio, one_mul]
  | equal => rw [(v.ordinary (by simp)).agree hx hs ht h, ratio, one_mul]
  | scale q =>
    rw [(v.ordinary (by simp)).blend hx hs ht ht h, ratio]
    push_cast
    ring

end Ordnance.Interval
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
