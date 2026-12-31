module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Pure response

Definitions for our arithmetic pressure construction (cf. P8 §72,
esp. §72.6–7, but working directly on one side using the tape's own
HN polygon, eventually for even a heated coefficient). We place them in the
same namespace as tape cut APIs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

open Arith _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K) (C : R.Bundle)

open Classical in
/-- Saturation rise, at each width, for a given input drive B.
On the primal side this is the **least** optimizer for capacity
at t (strict HN threshold). -/
def rise (B : ∀ w, S.Ecut C w) (t : ℝ) (w : ℝ) : S.Ecut C w :=
  if _ : Coherent R then
    OrderDual.toDual ((S.ET C w).degree.botOpt ⊥ (B w).ofDual t)
  else ⊥

/-- Asymptotic primal rank. In total units, i.e. eventually
equals `C.rank`, not normalized to 1. -/
def kappa (B : ∀ w, S.Ecut C w) (t : ℝ) : ℝ :=
  limUnder atTop fun w => rk (S.rise C B t w).ofDual / w

open Classical in
/-- Reaction level cuts in output slot L, at widths broad for L.
L should be regular and off the support of drive B.
The chosen auxiliary prime doesn't matter. -/
def react (B : ∀ w, S.Ecut C w) (L : Profile K.G) (t : ℝ) (v : ℝ) : S.Ecut C v :=
  if h : S.t.uses.Nonempty then
    let p := h.choose
    limUnder atTop fun w =>
      S.rad C p v w (S.rise C B t w ⊓ S.slot C w L)
  else ⊥

/-- Potential for activation. Half the (uncentered) second moment,
expressed via integrated tails. -/
def potential (B : ∀ w, S.Ecut C w) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi t, C.rank - S.kappa C B u

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
