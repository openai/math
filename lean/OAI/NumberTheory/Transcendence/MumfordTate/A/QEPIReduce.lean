module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.QEPI
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEff
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
import OAI.NumberTheory.Transcendence.MumfordTate.A.PIRep
import OAI.NumberTheory.Transcendence.MumfordTate.A.CommonRetract
import OAI.NumberTheory.Transcendence.Eff.Arithmetic
import OAI.NumberTheory.Transcendence.Eff.Finsets

/-!
# Reduction to the rounding problem

Combines cells by search for a common cell containing them as retracts,
then picks frames with integral Betti basis. Thus the KZ algorithm input
`QEPI` reduces to `MatrixPI`, a single period matrix in suitable frames.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Effective

open Cell

local notation "sℚ" => algebraMap ℚ ℂ

@[expose]
def perTuple {X : Cell (SchFT ℚ)} {i : ℤ} {n : Type}
    [Fintype n] [DecidableEq n] (f : X.Frames sℚ i n) (p : n × n) : ℂ :=
  f.period⁻¹ p.1 p.2

/-- The single-matrix problem, input Cell over ℚ with integral
Betti basis and any de Rham basis. -/
class MatrixPI : Prop where
  oracle : Can (ECELL ℚ X, INPUT i : ℤ,
    ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n], finData n ⟶ₑ
    INPUT f : X.Frames sℚ i n,
    ALL _ : X.IntegralBasis _ _ f.b, PIOracle (perTuple f))

/-- Particular mix of effective facts, for working over ℚ. -/
class QCellBasic : Prop where
  embeds : Can (embedsEff ℚ)
  esa : Can (INPUT x, esaC (Scheme.pt.toRingHom (Sp.pt sℚ) x))
  pull : Can (ECELL ℚ X Y, INPUT (f : X ⟶ Y) (i : ℤ),
    getE (Cell.pullB (Sp.pt sℚ) ℚ i f))
  base : Can (ringOps qbar)
  natural {X Y : Cell (SchFT ℚ)} (i : ℤ) (f : X ⟶ Y) (y) :
    X.period sℚ i (Cell.pullD i f y) =
      Cell.pullB (Sp.pt sℚ) ℂ i f (Y.period sℚ i y)

namespace QEPI

attribute [local effect] QCellBasic.embeds QCellBasic.esa QCellBasic.pull QCellBasic.base

private lemma coeff : Can (coeffData qbar) := by
  eff_use none
  · eff
  · rfl

private abbrev Maps {R : Type} [CommRing R] {ι : Type} (X : ι → Cell (SchFT R)) :=
  (Y : SCell R) × (∀ j, (X j ⟶ Y.obj) × (Y.obj ⟶ X j))

private lemma common [CellAPI] :
    Can (ERING R, EFIN ι,
      ALL (X : ι → Cell (SchFT R)) [∀ j, CellRep (X j)],
      (INPUT j, cellData (X j)) ⟶ₑ
      FIND p : Maps X, ∀ j, (p.2 j).1 ≫ (p.2 j).2 = 𝟙 _) := by
  eff_intro' R ι X
  eff_search
  · obtain ⟨D,_,r⟩ := exists_common_retract (fun _ => True) X fun _ _ => trivial
    obtain ⟨Y,rfl⟩ := SCell.surj D
    exact ⟨⟨Y, fun j => ((r j).some.i, (r j).some.r)⟩, fun j => (r j).some.retract⟩
  · eff
  · eff

private lemma perTupleEntry [HBFinite] [Frames.PeriodBC] [PIAPI] [QCellBasic] :
    Can (ECELL ℚ Y, INPUT i : ℤ,
      ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n], finData n ⟶ₑ
      INPUT f : Y.Frames sℚ i n,
      PIOracle (perTuple f) ⟶ₑ
      INPUT x φ, inPI (perTuple f) (Y.periodPair sℚ i x φ)) := by
  eff_intro Y _ _ i n _ _ _ _ f h x φ
  let := piRep (perTuple f)
  eff_have := PIAPI.setup (n × n) (perTuple f)
  · eff
  · eff
  · eff_apply h
  rw [f.periodPair_eq]
  simp_rw [eq_ratCast]
  eff_change getE (∑ b, (f.d.repr x b : ℂ) *
    (∑ a, (φ (f.b a) : ℂ) * perTuple f (a,b)))
  eff

theorem assemblyStep [MatrixPI] [PIAPI] [CellAPI] [Frames.Existence]
    [Frames.PeriodBC] [EDR] [IntegralEff] [QCellBasic] : QEPI where
  oracle := by
    intro _
    eff_intro ι _ _ X _ _ _ i x φ
    eff_obtain p hp := common ℚ ι X
    · eff
    · eff
    · eff
    eff_obtain f hf := FramesEff.integral ℚ p.1.obj sℚ i
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_have h := MatrixPI.oracle p.1.obj i (Fin f.1) f.2 hf
    · eff
    · eff
    · eff
    · eff
    unfold PIOracle
    eff_apply PIAPI.oracle (Fin f.1 × Fin f.1) (perTuple f.2)
    · eff
    · eff_apply h
    · eff
    · eff_intro j
      rw [Cell.periodPair_pull (p.2 j).1 (φ j)
        (y := Cell.pullD i (p.2 j).2 (x j))
        (by rw [← QCellBasic.natural, ← pullD_comp_apply, hp, pullD_id, LinearMap.id_apply])]
      eff_apply perTupleEntry
      · eff
      · eff
      · eff
      · eff
      · eff_apply h
      · eff
      · eff
    · eff_apply coeff

end QEPI
end OAI.NumberTheory.Transcendence.Effective
