module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Etching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.HasPatterns.PatternMap

/-! # Naturality of inscribed sections and tensor patterns -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n n' : ℕ} {K K' : Kit k} {m : Metering K} {m' : Metering K'}
variable {D D' : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
variable {U : Setup D P} {X : D.Test} {F : Panel K (K.ord n) X.base.unop}
variable {U' : Setup D' P'} {X' : D'.Test} {F' : Panel K' (K'.ord n') X'.base.unop}
variable {A : DisplayMap D' D} {u : Route K K' n n'}

variable (g : Page U X F m) (g' : Page U' X' F' m')
variable {h : K.V n →ₗ[ℝ] Γₘ U.family.O} {h' : K'.V n' →ₗ[ℝ] Γₘ U'.family.O}
variable (i : Inscribed U X F m h) (i' : Inscribed U' X' F' m' h')

include g i

theorem Page.ticketed : Ticketed U X F m h :=
  g.rated.ticket g.reaches i

theorem Page.patterns : U.family.HasPatterns h :=
  (g.ticketed i).patterns

variable [NeZero n] [NeZero n'] [HaveOmega k] [Points.HeightAPI k]
variable (b : Bridge X F m X' F' m' A u) (a : U.family.Mapping U'.family A)

include g' i' b a

theorem Bridge.inscription (v) :
    a.gpull (h v) = h' (u.pullV v) :=
  g'.eq (b.engraves g.valid g'.valid a (i v)) (i' _)

theorem Bridge.pattern (t) :
    (decMor _ a).sections (U.family.pattern h t) = U'.family.pattern h' (u.pullT t) :=
  (g.patterns i).transport (g'.patterns i') a u.pullV (b.inscription g g' i i' a) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
