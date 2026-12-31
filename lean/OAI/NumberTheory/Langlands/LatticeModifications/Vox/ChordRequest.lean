module

public import OAI.NumberTheory.Langlands.LatticeModifications.PlaySynch
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
import OAI.NumberTheory.Langlands.LatticeModifications.Synchronize
import OAI.NumberTheory.Langlands.LatticeModifications.Messages

/-!
Requests on depth and offset that guarantee chords agree closely.
They may depend on the scalar (Vox), chip, color bound and microscope.
They do not depend on color, quake, sites or width H.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Tags.String FieldSetup

namespace Vox
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] (D : Vox R p C)
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} (l : S.Scope p)

def Sounding (x : Chip) (B : ℝ) (m : Micro) (u : ℝ × Offset S.n F) : Prop :=
  ∀ {q : l.Quake} {s} {y y' : q.Site s} {a b : Offset S.n F} {w : l.Window},
    y'.label = l.view y.label w → a⁻¹ * w.1 * b = u.2 →
    ∀ {H}, 0 < H → Synch (u.1 * H) y.string (q.shift w.2.1 y'.string) →
      ∀ {t}, Ordered p q.shape s t → ‖t‖ ≤ B →
      ∀ j,
        let Y := (y.offset a).songs t m j
        let Y' := (y'.offset b).songs t m j
        let T := m.lg^2 * H
        D.OnAir S.chassis x m → Y.Clear → Y'.Clear →
          (10 * m.soot + m.soot) * m.peak ≤ 1 / (4 * m.peak ^ 6) →
          (D.vibe Y).Taut x ∧ (D.vibe Y').Taut x ∧
            dist (((D.vibe Y).voltage x).point T) (((D.vibe Y').voltage x).point T)
              ≤ T / (4 * m.peak ^ 6)

variable [HaveTrajectory] [HaveLocale] [SoftWarpAPI]

lemma sounding (x : Chip) (B : ℝ) (m : Micro) (hd : D.choir.Valid) :
    ∀ᶠ u in requests S, D.Sounding l x B m u := by
  have h (j : m.Leaf) (r : S.chassis.Row m j) :=
    play_synch l (S.chassis.summand m j r) (S.chassis.variant m j r)
      B (S.chassis.shift m j r)
      (show 0 < x.leafAmp m j * (m.M^2 * m.lg^2) by positivity)
      (hd.player 1) (S.chassis.msg_valid D.tuner m j r) m.soot_pos
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (h j))] with u hu
  intro q s y y' a b w hl hu' H hH hs t ht hb j Y Y' T air c c' ok
  refine ⟨air.taut c, air.taut c', ?_⟩
  have hp : 0 ≤ T := by unfold T; positivity
  apply le_trans _ (show (10*m.soot + m.soot) * m.peak * T ≤ _ by
    rw [div_eq_mul_one_div, mul_comm T]
    exact mul_le_mul_of_nonneg_right ok hp)
  refine Choir.voltage_close (S := Y) (S' := Y') (Q := D.choir) (z := D.tuner)
    (fun r => air.inTune _ _ _ (c r).1 (c r).2)
    (fun r => air.inTune _ _ _ (c' r).1 (c' r).2) (air.taut c) m.soot_pos.le hp ?_
  intro t' r
  exact hu j r hl hu' hH (show t' = _ by simp only [t', T, mul_assoc]) hs ht hb

end Vox
end OAI.NumberTheory.Langlands.LatticeModifications
