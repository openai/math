/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Stability
public import OAI.NumberTheory.RankCircuits.Flags.Leakage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

/-- Almost split at every radial projector in integrated leakage. -/
def RadialView.Pieced {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (P : RadialView V)
    (g : Scale) (X : V.Flag) : Prop :=
  ∀ t : ℝˢ, g.Tiny (X.leak (P t) X).val

variable (z : Station) {V : z.C.Obj}

/-- Stable under vertical scalar actions, in integrated leakage. -/
def ScalarSettledFor (v : z.mat → V ⟶ₕ V) (g : Scale) (X : V.Flag) : Prop :=
  ∀ c : z.k.K, g.Mod (z.price (z.scalar c)) → g.Tiny (X.leak (v (z.scalar c)) X).val

/-- Stable in integrated leakage. -/
structure SettledFor (P : RadialView V) (v : z.mat → V ⟶ₕ V)
    (g : Scale) (X : V.Flag) : Prop where
  pieced : P.Pieced g X
  scalar : ScalarSettledFor z v g X


/-- Stable under vertical scalar actions, in integrated leakage. -/
abbrev Station.ScalarSettled (s : Slot) := ScalarSettledFor z (z.ver s)

/-- Stable in integrated leakage. -/
abbrev Station.Settled (s : Slot) := SettledFor z (z.rad s) (z.ver s)

end OAI.NumberTheory.RankCircuits.Square
