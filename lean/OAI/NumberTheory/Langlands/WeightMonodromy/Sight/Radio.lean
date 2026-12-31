module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local.Ticket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelPlus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Capture
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Conductor.Stretch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Aperture

/-!
# Passive tickets from raw chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN ArithmeticGeometry.Langlands.Adic Thick

variable [Env] {p : ℕ} [Fact p.Prime]

/-- Raw chips make good probe families. -/
def BeamOK {g : Geo finiteKit} [Control g] [Split g]
    (chip : ∀ s, WChip g p .base s) (adm : Jets.Admissibility p g) : Prop :=
  ∀ (d : Drift p) (q : d.Trial) j, adm d q j →
    ∀ Ω [Finite Ω] [Nonempty Ω] (k : Probe Ω d) (t : ℝ), 0 ≤ t →
      j.good (fun i => k.ray (chip k.level) (q.pt i) (q.τ i * t))

namespace Recorder.Local

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS.Stage C n}
  {W : World kit V} {F}
  {k : ℝ}
  {Gs : ℕ → Geo finiteKit} [∀ j, Control (Gs j)] [∀ j, Split (Gs j)]
  [LiftGeo.SolidAPI]
  {δ : ℝ} {R : Recorder T δ} {v : V}
  {D : R.Local v p}
  {L : Lift W S F} {f : LMS.Resize (S := S.L v) 0 k (T.L v)}
  {m : GeoUL family.lens thickDiv Gs (W.loc v)}
  {chip : ∀ j s, WChip (Gs j) p .base s}
  {adm : ∀ i, Jets.Admissibility p (Gs i)}
  (P : D.Runtime L f m chip)
  (beam : ∀ i, BeamOK (chip i) (adm i))
  {G Ω : Type} [Finite Ω] [Nonempty Ω]
  {ρ : Gp p → G} {r : Slate G (Probe Ω (p := p))} {s : Shot r.q}

include P beam

theorem Runtime.ticket {c c'}
    (ap : Aperture s m (L.loc v) adm c) (hc : c.Stretches c' f)
    (hs : Capture ρ r s) (Ξ : Type) [Finite Ξ] [Nonempty Ξ] :
    D.Ticket Ξ r s c' := by
  intro z hz t ht
  let u := P.run Ξ r.q z (t*r.w) (mul_nonneg ht.1 r.w.property.le)
  have h := ap u.y u.raw u.rep u.tight
    ((u.rep (.inr (.inr r.q.c))).unique (by
      simp_rw [u.vanish]
      exact m.zero _))
    (.of_forall fun i => by
      refine ⟨s.captured 0 ?_ (u.vanish i), fun j hj => u.good i j (fun z t ht => ?_)⟩
      · exact Filter.Eventually.mono (hs.probe z hz) fun x hx =>
          u.terminal i (mul_le_mul_of_nonneg_right ht.2 r.w.property.le) hx
      · simp_rw [mul_comm t]
        exact beam i _ _ _ hj Ω z t ht)
  have h' := (hc h).act (P.iso _)
  simp_rw [u.path] at h'
  have terminal (x) : r.q.τ (.inr (.inl x)) = 1 := rfl
  have center : t*r.w*r.q.τ (.inl ()) = t*r.v := by
    rw [mul_assoc, r.width, mul_comm r.q.η]; rfl
  simp only [terminal, mul_one, center] at h'
  exact h'

end Recorder.Local
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
