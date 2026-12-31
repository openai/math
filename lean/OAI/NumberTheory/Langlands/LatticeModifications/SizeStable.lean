module

public import OAI.NumberTheory.Langlands.LatticeModifications.SizeBasic

/-!
# Stability of size
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Gauge

variable {n : ℕ} {E R : Type} [NormedCommRing R] [IsUltrametricDist R]

lemma Agrees.pole {x y : Gauge n E R} {δ r : ℝ} (h : x.Agrees y δ)
    (hx : x.Pole r) (le : -δ ≤ r) : y.Pole r :=
  ⟨by simpa using hx.1.sub (h.1.mono le),
    by simpa using hx.2.sub (h.2.mono le)⟩

end Gauge

namespace Wall

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

lemma Scene.MerTune.Agrees.size {C' : Scene S F} {u : C.MerTune Q} {v : C'.MerTune Q}
    {δ r : ℝ} (h : u.Agrees v δ) (hu : u.Size r) (hδ : 0 ≤ δ) : v.Size r :=
  have le := (neg_nonpos.mpr hδ).trans hu.nonneg
  ⟨hu.nonneg,
    ⟨fun i j => (h.before i j).pole (hu.data.before i j) le,
      fun i => (h.last i).pole (hu.data.last i) le⟩,
    fun i => (h.close i).pole (hu.close i) le,
    fun i => (h.tail i).pole (hu.tail i) le⟩

lemma Shape.Matrices.Agrees.mono {B : Type} [NormedCommRing B] {x y : S.Matrices B}
    {δ ε} (h : x.Agrees y δ) (le : ε ≤ δ) : x.Agrees y ε :=
  ⟨fun i j => (h.before i j).mono le, fun i => (h.last i).mono le⟩

end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
