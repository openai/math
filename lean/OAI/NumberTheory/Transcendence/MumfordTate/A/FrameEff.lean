module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Frames
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff
public import OAI.NumberTheory.Transcendence.Eff.VectorBasis

/-!
# Internal representation for frames on cohomology

Here we use the standard representations for bases (with coordinate
computation as part of the data on a basis). External input formats
(e.g., give a Betti basis via a dual homology basis) are separate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective

instance repFrames {K : Type} [Field K] [ERep K] (X : Cell (SchFT K)) [CellRep X]
    (s : K →+* ℂ) (i : ℤ) (n : Type) [ERep n] : ERep (X.Frames s i n) :=
  .via fun f => (f.b, f.d)

namespace FramesEff

open Cell Module

local macro "FRAME " X:ident ppSpace s:ident ppSpace i:ident ppSpace n:ident ", "
    t:term : term =>
  `(ALL (K : Type) [Field K] [ERep K]
      ($X:ident : Cell (SchFT K)) [CellRep $X]
      ($s:ident : K →+* ℂ) ($i:ident : ℤ) ($n:ident : Type) [ERep $n], $t)

@[effect] lemma projections :
    Can (FRAME X s i n, INPUT f : X.Frames s i n, getE f.b ∧ₑ getE f.d) := by
  eff_intro _ _ _ _ _ _ _ _ _ (f,h)
  eff_apply h

@[effect] lemma mk :
    Can (FRAME X s i n, INPUT b d, getE (Frames.mk b d : X.Frames s i n)) := by
  eff_intro _ _ _ _ _ _ _ _ _ b d
  eff_change getE b ∧ₑ getE d
  eff

@[effect] lemma reindex :
    Can (FRAME X s i n, ALL (m : Type) [ERep m],
      INPUT (f : X.Frames s i n) (e : n ≃ m), getE (f.reindex e)) := by
  unfold Frames.reindex
  eff

variable [Frames.Existence] [EDR]

/-- Complete frames from the Betti basis. -/
lemma extend :
    Can (EDRFIELD K, ECELL K X, ALL s : K →+* ℂ, INPUT i, EFIN n,
      INPUT b : Basis n ℚ (X.HB (Sp.pt s) ℚ i),
      FIND f : X.Frames s i n, f.b = b) := by
  eff_intro K _ _ _ _ X _ _ s i n _ _ _ b
  eff_obtain d := can_element (Basis n K (X.HD i)) ⟨(Frames.ofB b).d⟩
  · eff
  eff_use ⟨b,d⟩
  · eff
  · rfl

/-- Produce frames with integral Betti basis. -/
lemma integral [IntegralEff] :
    Can (EDRFIELD K, ECELL K X, ALL s : K →+* ℂ, INPUT i,
      (INPUT x, esaC (Scheme.pt.toRingHom (Sp.pt s) x)) ⟶ₑ
      FIND f : Σ n : ℕ, X.Frames s i (Fin n),
        X.IntegralBasis _ _ f.2.b) := by
  eff_intro K _ _ _ _ X _ _ s i _
  eff_obtain b hb := IntegralEff.basis K (Sp.pt s) X i
  · eff
  · eff
  · eff
  · eff
  eff_obtain f hf := extend K X s i (Fin b.1) b.2
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use ⟨_, f⟩
  · eff
  · change X.IntegralBasis _ _ f.b
    rwa [hf]

end FramesEff
end OAI.NumberTheory.Transcendence.Effective
