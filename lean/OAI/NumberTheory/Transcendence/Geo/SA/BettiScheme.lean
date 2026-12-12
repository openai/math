module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiSchemeDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.SchemeLow
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCompute
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiBasis
public import OAI.NumberTheory.Transcendence.Geo.SA.EffAn
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellBasicEff
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-! # Effective Betti cohomology of schemes

Wrappers for `eff`: `cellSAData` for a cell under the
analytic fiber functor (`EBASE`) or probe functor (`baseFamily`).
Use with `[AnSA] [BettiCompute] [CellAPI] [AG]` (or the relevant
components). See `BettiCompute` for algorithms (specs) computing
the cohomology groups, `EffAn` for semialgebraic geometry of schemes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective
open Geo


section

variable {R T : Type} [CommRing R] [TopologicalSpace T] (e : C(T, (Sp R).pt ℂ))
    (X : SchFT R)

instance [SACoord T] : SACoord ((SFT.anProbe e).obj X) :=
  (inferInstance : SACoord (AnProbe X e))

instance [SACode T] [ERep R] [AGFrame X] : SACode ((SFT.anProbe e).obj X) :=
  (inferInstance : SACode (AnProbe X e))

end

namespace AnSA

@[effect] lemma fiber_obj [AnSA] :
    Can (ERING R, ESCH R X, EBASE R s, spaceData ((SFT.anFunctor s).obj X)) :=
  fiber

@[effect] lemma probe_obj [AnSpace] :
    Can (ERING R, ESCH R X, ESPACE T, ALL e : C(T, (Sp R).pt ℂ),
      baseFamily e ⟶ₑ spaceData ((SFT.anProbe e).obj X)) :=
  AnSpace.probe

variable [AnSA] [FullMapAPI]

@[effect] lemma fiber_map :
    Can (ERING R, ESCH R X Y, ALL s : (Sp R).pt ℂ,
      INPUT f : X ⟶ Y, getE ((SFT.anFunctor s).map f)) :=
  sft_pt

@[effect] lemma probe_map :
    Can (ERING R, ESCH R X Y,
      ALL (T : Type) [TopologicalSpace T] [SACode T] (e : C(T, (Sp R).pt ℂ)),
        INPUT f : X ⟶ Y, getE ((SFT.anProbe e).map f)) := by
  eff_intro' R X Y T e f
  eff_change esa (fun z : AnProbe X e => (f.hom.pt z.val.1, z.val.2))
  esa_eff

variable [FreeAbAPI]

lemma fiber_cell :
    Can (ERING R, ECELL R A, EBASE R s, cellSAData A (SFT.anFunctor s)) := by eff

lemma fiber_cellMap :
    Can (ERING R, ECELL R A B, ALL s : (Sp R).pt ℂ,
      INPUT f : A ⟶ B, cellSAMap (SFT.anFunctor s) f) := by eff


lemma probe_cell :
    Can (ERING R, ECELL R A, ESPACE T,
      ALL e : C(T, (Sp R).pt ℂ), baseFamily e ⟶ₑ cellSAData A (SFT.anProbe e)) := by eff

lemma probe_cellMap :
    Can (ERING R, ECELL R A B,
      ALL (T : Type) [TopologicalSpace T] [SACode T] (e : C(T, (Sp R).pt ℂ)),
        INPUT f : A ⟶ B, cellSAMap (SFT.anProbe e) f) := by eff

section
-- Whole-task rules as shortcuts.
attribute [local irreducible] cellSAData cellSAMap
attribute [effect] fiber_cell probe_cell fiber_cellMap probe_cellMap
end

variable [BettiCompute]

example : Can (ERING R, ECELL R A, EBASE R s, INPUT i, abData (A.HB s ℤ i)) := by eff

example : Can (ERING R, ECELL R A, ESPACE T,
    ALL e : C(T, (Sp R).pt ℂ), baseFamily e ⟶ₑ
      INPUT i, basisData ℚ (A.probeB e ℚ i)) := by eff

end AnSA
end OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Bridge to finite format -/

/-- Mutual computability of Betti bases
in the ordinary representation for linear algebra
and in the dual cycle format. -/
class BettiBasisAPI : Prop where
  read : Can (ERING R, ECELL R A, EBASE R s, INPUT n, EFIN ι,
    ALL b : Module.Basis ι ℚ (A.HB s ℚ n), bettiBasis b ⟶ₑ getE b)
  write : Can (ERING R, ECELL R A, EBASE R s, INPUT n, EFIN ι,
    INPUT b : Module.Basis ι ℚ (A.HB s ℚ n), bettiBasis b)

namespace BettiBasisAPI

lemma find_basis [AnSA] [FullMapAPI] [FreeAbAPI] [BettiCompute] [BettiBasisAPI] :
    Can (ERING R, ECELL R A, EBASE R s, INPUT n,
      SOME m : ℕ, getE m ∧ₑ SOME b : Module.Basis (Fin m) ℚ (A.HB s ℚ n), bettiBasis b) := by
  eff_intro' R A s n
  eff_obtain p : basisData ℚ (A.HB s ℚ n)
  · eff
  eff_use p.1
  eff_split
  · eff
  eff_use p.2
  eff_apply write
  all_goals eff

end BettiBasisAPI
end OAI.NumberTheory.Transcendence.Effective
