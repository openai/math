module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeMeal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Static

/-! Payload stack trim; cube/band iso via Harbor. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine

variable {U : UFrame I} {L : Lamps M} {A B : Finset ℕ} {p q s x : Batch M.N}

theorem Trim.hoist {a : Wire M}
    (e : Rib q (p.mul (.pure a))) (h : Trim U p) (f : Funded U a) : Trim U q :=
  let u : Telex (tensor (M.value p) a) (M.value q) :=
    fun i => (M.bench i).F.map (Freight.hoist p a e i).hom
  have w : Wired U u :=
    Eventually.of_forall fun i => (M.bench i).F.map_isIso (IsoA.hom_isIso _)
  w.funded.mp (h.tensor f)

theorem Trim.wr {a : Wire M} {v : Grain M.N} (h : Trim U (stack s v.box x))
    (f : Funded U a) : Trim U (stack s (v.wr a).box x) :=
  h.hoist (sling s v a x) f

theorem Trim.load {v : Grain M.N} (h : Trim U (stack s v.box x))
    (f : Trim U p) : Trim U (stack s (load p v).box x) :=
  h.wr f

theorem Trim.cargo {v : Batch M.N} (h : Trim U (stack s v x))
    (f : Trim U p) : Trim U (stack s (v.mul (cargo p)) x) :=
  h.hoist (shiftR _ _ _ _) f

namespace Harbor
variable [Serre.Available.{0}] (h : Harbor U M A B) (a : Port U A p) (L : Lamps M) (d : Bool)
include h a

theorem cubeMeal {v : Grain M.N} (b : Port U B (stack s v.box x)) :
    (mealMap U L (cube d p s v x)).IsIso :=
  cube_iso d L h.solo h.sep a.stays b.stays

theorem bannerMeal {v : Batch M.N} (b : Port U B (stack s v x)) :
    (mealMap U L (banner d p s v x)).IsIso :=
  banner_iso d L h.solo h.sep a.stays b.stays

