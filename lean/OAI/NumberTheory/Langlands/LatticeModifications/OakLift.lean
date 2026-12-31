module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTip

/-! # Lifting and the effect on endpoints -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

namespace oak

variable {c : isoJet p k n E l A} {j : isoJet p k n E t A}
    {x b : ghostGauge p k n E A} (h : Fits σ a c j)

lemma twist_eq {z}
    (hc : c = ofGauge l z b)
    (hj : j = ofGauge t (latSpace.std p n E A) x⁻¹)
    (room : CanShift t c ((tgt ..).app j)) :
    (isoJet.F p k n t 1 σ).app j = castAfter j c room ↔
      j = ofGauge t (latSpace.std p n E A) (((ghostGauge.F p k n 1 σ).app x * b)⁻¹) := by
  subst c j
  exact twist_iff ..

/-- A lift of a clutch-key pair. -/
structure Lifts (c : isoJet p k n E l A) (j : isoJet p k n E t A)
    (x b : ghostGauge p k n E A) : Prop where
  clutch : c = ofGauge l ((src ..).app c) b
  key : j = ofGauge t (latSpace.std p n E A) x⁻¹


lemma Lifts.map (g : Lifts c j x b) (φ : A ⟶ B) :
    Lifts ((isoJet ..).map φ c) ((isoJet ..).map φ j)
      ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ b) where
  clutch := by rw [Hom.naturality,← map_ofGauge]; exact congrArg _ g.clutch
  key := by rw [g.key,map_ofGauge,latSpace.map_std,Gr.base_inv]

lemma Lifts.tgt (g : Lifts c j x b) :
    (tgt ..).app c = (latSpace.ghostAc ..).act b ((src ..).app c) := by
  rw [← tgt_ofGauge (l := l), ← g.clutch]

include h

lemma Fits.local_lift :
    ZLocal A (fun φ => ∃ x b, Lifts ((isoJet ..).map φ c) ((isoJet ..).map φ j) x b) := by
  refine ((locally_gauge_src _ c rfl).and (locally_gauge_src _ j h.std)).mono ?_
  rintro B φ ⟨⟨b,hb⟩,⟨x,hx⟩⟩
  refine ⟨x⁻¹,b,by rw [Hom.naturality,hb],?_⟩
  rw [latSpace.map_std] at hx
  rw [inv_inv,hx]

lemma Fits.lang (g : Lifts c j x b) :
    j = ofGauge t (latSpace.std p n E A) (((ghostGauge.F p k n 1 σ).app x * b)⁻¹) :=
  (twist_eq g.clutch g.key h.room).mp h.twist


variable (le : (a : ℕ∞) + a ≤ t)

lemma Fits.tip_src (g : Lifts c j x b) :
    (latSpace.ghostAc ..).act ((ghostGauge.F p k n 1 σ).app x)
      ((latSpace.F p k n 1 σ).app ((src ..).app c)) =
        (latSpace.F p k n 1 σ).app (h.tip le) := by
  rw [← latSpace.F_gauge, h.tip_eq le g.key]

lemma Fits.tip_tgt (g : Lifts c j x b) :
    (latSpace.ghostAc ..).act ((ghostGauge.F p k n 1 σ).app x) ((tgt ..).app c) =
      h.tip le := by
  rw [g.tgt, ← Gr.Ac.mul_act, ← h.tip_eq le (h.lang g)]

end oak
end OAI.NumberTheory.Langlands.LatticeModifications
