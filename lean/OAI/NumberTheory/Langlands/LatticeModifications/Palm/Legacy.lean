module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Sustain.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.March
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-!
# Legacy theorem interface

Extracting a summand from categorical readings over a pawn.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open Supply Emission PIT Wall Teller XP Keel Lab DG

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ}

namespace Pawn

variable (P : Pawn x U F m p)

def ration (j) : (Option F → ℚ) →ₗ[ℚ] ((P.Q j).ι → ℚ) where
  toFun z := (P.Q j).costs.pair (fun i => z (some i), z none • P.v j)
  map_add' _ _ := by rw [← map_add, Pi.add_apply, add_smul]; rfl
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul, Pi.smul_apply, smul_assoc]; rfl

abbrev path (j) := Route.ofRat (P.ration j)

theorem rail (j) : (P.path j).comp (railPath F) = (P.Q j).dir.old := by
  unfold path railPath
  rw [← Route.ofRat_comp]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  change (P.Q j).costs.pair (x, (0 : ℚ) • P.v j) = _
  rw [zero_smul]
  rfl

variable [Serre.Available.{0}]

abbrev scene := P.t.scene U F P.a m

abbrev Feasible := ∀ j, (P.D j).berth.feasible

@[instance_reducible]
def table (φ : P.Feasible) : Catalog P.J (wedge F P.a).cone where
  idx j := (P.Q j).ι
  M j := (P.Q j).cone
  A j := ((P.D j).berth.till (φ j)).home
  path := P.path

variable {P}

namespace Fits

variable (h : P.Fits b n)

def parade (h : P.Fits b n) (j) : (yard.box P.scene.seed).Map (P.D j).berth.B.seeds :=
  march _ _ (h.nonneg j) (P.ρ j) (fun _ => (h.aim j).eff)

/-- Each year prepared as a fan. -/
def fan (h : P.Fits b n) (φ : P.Feasible) (j) :
    (yard.box P.scene.seed).Rep ((P.table φ).C j).Obj :=
  (P.D j).berth.seed.pre (h.parade j)

structure Legacy (φ : P.Feasible) : Prop where
  lot (j) : (P.table φ).Lot (F.light n) j
  quiet (j) : (h.fan φ j).Quiet
  sustain (mode) : Sustain P.scene mode (P.table φ) (h.fan φ)

lemma Legacy.stock {h : P.Fits b n} {φ} (k : h.Legacy φ) :
    (P.table φ).Stock (F.light n) :=
  ⟨h.ci, inferInstance, Filter.Eventually.of_forall k.lot⟩

end Fits
end Pawn

class LegacyLaw : Prop where
  get [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Pawn x U F m p} {b n} (h : P.Fits b n) (φ : P.Feasible) :
    h.Legacy φ

theorem Pawn.Fits.legacy [Serre.Available.{0}] [LegacyLaw]
    {P : Pawn x U F m p} (h : P.Fits b n) (φ : P.Feasible) :
    h.Legacy φ := LegacyLaw.get h φ

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
