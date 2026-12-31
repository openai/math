module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Nulls
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# The test kernel is ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

namespace Pen

variable (P : g.Pen W) {r r' : (B.script S W).Record}

theorem ker_terms (h : r.Sound) {ι : Type} [Fintype ι] (D) (A : ι → Badges) :
    P.T.pre ((P.piece r).termsπ D A) ⊥ = P.e (g.nulls W r D A) := by
  erw [null_terms, nulls, P.e.app_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  erw [P.e.app_pre, P.e.app_cyl, ← P.core_eq h]

theorem ker_test (h : r.Sound) (c : Cell Badge) :
    P.T.pre ((P.piece r).test c) ⊥ = P.e (g.ink W r c) := by
  erw [ink, P.e.app_pre, ← P.ker_terms h]
  exact P.T.pre_seq _ _ ⊥

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
