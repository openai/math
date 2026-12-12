module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry

/-! ## Measuring curves with at least two punctures in the plane

Strengthens the `TameGeometry` interface: we can arrange a nonzero
puncture in addition to the punctures at zero and infinity.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace TameFamily

variable {F : Farm}

namespace Curve

def Big {G : TameFamily F} (B : G.Curve) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ Polynomial.aeval z B.C.d = 0

class FortificationBig : Prop where
  fortify {F : Farm} {G : TameFamily F} (B : G.Curve) (hb : B.Big) (p : Nat.Primes)
    {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x)
    (h : Captures B.slice.g γ) :
    ∃ B' : G.Curve, B'.Big ∧ B'.Fortified p ∧ Captures B'.slice.g γ

lemma Big.card {G : TameFamily F} {B : G.Curve} (h : B.Big) :
    2 ≤ (B.C.line.poles (algebraMap ℚ ℂ)).card := by
  obtain ⟨z, hz, vz⟩ := h
  apply Finset.one_lt_card.mpr
  refine ⟨z, (B.C.line.mem_poles _ _).mpr vz, 0, (B.C.line.mem_poles _ _).mpr ?_, hz⟩
  simpa [Polynomial.eval₂_at_zero] using B.C.aff.coeff_zero

end Curve

def HasCurvesBig (G : TameFamily F) : Prop :=
  ∀ (p : Nat.Primes) {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x),
    ∃ B : G.Curve, B.Big ∧ B.Fortified p ∧ Captures B.slice.g γ

lemma HasCurvesBig.hasCurves {G : TameFamily F} (h : G.HasCurvesBig) :
    G.HasCurves := by
  intro p _ _ γ
  obtain ⟨B, _, h⟩ := h p γ
  exact ⟨B, h⟩

end TameFamily

class TameGeometryBig : Prop where
  exists_family (F : Farm) : ∃ G : TameFamily F, G.HasCurvesBig

theorem TameGeometry.assemblyStep [TameGeometryBig] : TameGeometry :=
  ⟨fun F ↦ (TameGeometryBig.exists_family F).imp (fun _ ↦ TameFamily.HasCurvesBig.hasCurves)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
