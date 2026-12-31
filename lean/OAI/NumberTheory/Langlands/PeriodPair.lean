module

public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.ArithmeticGeometry.Langlands.DVRPair

/-!
# The period pair

The pair consisting of the de Rham DVR and the φ-fixed ring. We also
state the extension property (a further API to be obtained via realization,
used in the Riemann–Roch argument).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands.PeriodRR

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

/-- The φ-fixed ring. -/
def BCris.phiFixed : Subalgebra ℚ_[p] (BCris p) :=
  (phi p).toAlgHom.equalizer (AlgHom.id _ _)

/-- The image of the φ-fixed ring. -/
def BdR.affine : Subalgebra ℚ_[p] (BdR p) :=
  (BCris.phiFixed p).map (IsScalarTower.toAlgHom ..)

variable {p}

@[simp] theorem BCris.mem_phiFixed {x : BCris p} :
    x ∈ phiFixed p ↔ phi p x = x := Iff.rfl

theorem BdR.mem_affine {x : BdR p} :
    x ∈ affine p ↔ ∃ y : BCris p, BCris.phi p y = y ∧ algebraMap _ _ y = x := Iff.rfl

namespace BdR

variable [PeriodRingFacts]

theorem map_mem_affine {y : BCris p} :
    algebraMap _ _ y ∈ affine p ↔ BCris.phi p y = y := by
  refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
  rintro ⟨x, hx, hxy⟩
  obtain rfl := BCris.injective p hxy
  exact hx

theorem smul_mem_affine (g : Gp p) {x : BdR p} (hx : x ∈ affine p) :
    g • x ∈ affine p := by
  obtain ⟨y, hy, rfl⟩ := mem_affine.mp hx
  rw [smul_cris, map_mem_affine, ← BCris.smul_phi, hy]

variable (p)

theorem affine_fundamental : (BdRPlus.dvr p).Fundamental (affine p) where
  constants := by
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := mem_affine.mp hx
    obtain ⟨a, rfl⟩ := BCris.constants y hy h
    exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩
  approx x := by
    obtain ⟨y, hy, h⟩ := fundamental x
    exact ⟨_, map_mem_affine.mpr hy, h⟩

/-- The resulting pair. -/
def pair : Pair (BdR p) :=
  (BdRPlus.dvr p).pair _ (affine_fundamental p)

theorem pair_A : (pair p).A = (affine p).toSubring := rfl
theorem pair_O : (pair p).O = (algebraMap (BdRPlus p) (BdR p)).range := rfl
theorem pair_t : (pair p).t = t p := rfl

theorem pair_res (z : (pair p).O) (x : BdRPlus p) (hx : algebraMap _ (BdR p) x = z) :
    (pair p).res z = BdRPlus.theta p x :=
  (BdRPlus.dvr p).res_eq _ _ z x hx

end BdR

/-- The extension property of the period pair. -/
class PeriodPairExtension [PeriodRingFacts] : Prop where
  nonempty (p : ℕ) [Fact p.Prime] : Nonempty (Extension (BdR.pair p))

end OAI.NumberTheory.Langlands
