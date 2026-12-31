module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb

/-!
# Moving plumb slice

Interface for approximating at spring times.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape Axle Filter

variable {R : Roster} {S : Shape R} {A : R.Alg}

lemma Shape.full_reedRise (z : R.meadow S.Rung A) :
    S.full ((S.reedRise ⊤).app z) = rise (fun i => core.proj R.p _ (z i)) := by
  refine Eq.trans ?_ (map_rise (core.proj R.p A).hom.toRingHom z)
  exact congrArg (fun f => Matrices.map f (rise z))
    (show (R.unjet A).comp JetRing.of = WittVector.map (core.proj R.p A).hom.toRingHom from
      RingHom.ext R.unjet_of)

lemma Badge.full_plumb (b : Badge S R.home) (z : R.meadow S.Rung A) :
    S.full (b.plumb.app z) =
      Matrices.map (WittVector.map (fromBase A).hom.toRingHom) (S.full b.data) *
      rise (fun i => core.proj R.p _ (z i)) := by
  rw [← S.full_map, ← S.full_reedRise]
  exact map_mul (Matrices.map (R.unjet A)) _ _

open Polynomial in
class Axle.DriftLaw (S : Shape R) : Prop where
  eventually {F : FieldOver R.toGround} (t : ℕ → unitBall F.K)
    (small : ∀ i, ‖t i‖ < 1)
    (eventually_approx : ∀ x : unitBall F.K, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∃ f : R.k[X], ‖x - aeval (t i) f‖ < ε)
    (s : ℝ) (L : ℕ) (p : Pilot S F) :
    ∀ᶠ i in atTop, ∀ {D : Setting R} (a : Axle D S),
      a.draw = p.badge.plumb →
      ∃ b : a.Float, b.Ready ∧ ∀ (u : b.I F.ring) (z : R.meadow S.Rung F.ring),
        core.proj R.p _ (b.time.app u) = (t i : F.ring) →
        Agrees (mixed F s L)
          (S.full p.data * rise (fun j => core.proj R.p _ (z j)))
          (S.full (b.draw.app (u,z)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
