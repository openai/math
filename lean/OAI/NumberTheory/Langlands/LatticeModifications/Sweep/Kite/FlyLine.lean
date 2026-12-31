module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Resound
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spindle

/-!
# Taut cable
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Kite
open Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}
open Lab
variable [PricingAPI] [RoofLaw] {k : Kite M X Y}

variable [ComparisonAPI] [BUP.Law]
  [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]
  [VerticalAPI] [RFAPI]
variable {m : Meter} {t y : ℚ} {a r : ℝ} {b : k.v.Packet}

lemma Flies.steady (h : k.Ready d) (f : k.Flies d m t a r) (s : k.Sync y b) :
    m.Clutches X X (k.rack.T b).tgt.h.obj a ((y:ℝ)-t) r :=
  (f.static h.x.rod.some s.1).of_track fun v => ⟨v,.refl,h.track₂ s s.1 _ v⟩

variable {w : M} {ξ : ℝ} {R : Rigging} {home : ℚ → Set X.C.Obj}

lemma Flies.taut (h : k.Ready d) (f : k.Flies d R.meter t a r)
    (hr : 0 < r) (ty : t ≤ y) (s : k.Sync y b)
    (cov : k.Covers R.bulletin home w t y a ξ r)
    (src : ∀ u : ℚ, y ≤ u → ∃ b', k.Sync u b' ∧
      ∀ v l, (X.price I).Ge l v → (X.price I).Ge l ((k.rack.T b').src.h.obj v))
    (p : k.x.Rod d) (q : k.y.Rod d) :
    (k.cable p b w t y a r).Taut (k.y.sonar k.drum q) R home ξ where
  pos := hr
  ty := ty
  steady := f.steady h s
  promise := cov b s
  motion := by
    have m := f.motion (k.x.tuned p t)
    rw [sub_self] at m
    apply m.of_track
    intro v
    exact ⟨v,.refl,.iso (Row.tgtIso (k.tapRow p t v))⟩


  static u hu v := by
    rw [Sonar.listen,Tuner.hear]
    exact f.static p (k.y.tuned q u) I _ hu v
  source u le v l g := by
    obtain ⟨_,sync,g'⟩ := src u le
    rw [Sonar.listen,Tuner.hear]
    exact ((h.track₁ sync (k.y.tuned q u) p v).ge I l).mp (g' v l g)
  alpha v z l := by
    rw [Sonar.listen,Tuner.hear]
    exact (h.resound s (k.y.tuned q y) p v z l w).symm


lemma Ready.coverOne {B : Bulletin}
    (h : k.Ready d) (s : k.Sync y b)
    (cov : B.Quote home (k.push b w) a ((y:ℝ)-t) ξ r) :
    k.Covers B home w t y a ξ r := by
  intro c u l z b k' η ε e a' c' x'
  unfold GateStock.task
  simp_rw [h.same u s]
  exact cov l z b k' η ε e a' c' x'

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
