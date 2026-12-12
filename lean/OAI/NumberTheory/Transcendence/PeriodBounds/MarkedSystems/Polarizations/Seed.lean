module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.TangentialMarking
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups

variable {p : ℕ} [Fact p.Prime] {H : Hall}
variable {m n k : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq k] [Fintype k]

namespace Cage.TangentialMarking

variable {C : Cage H} (T : C.TangentialMarking)

/-- Flag on a vertical half-plane (values outside irrelevant). -/
def flag (V : HodgeSystem p C.W n) (x : H.Mark) (z : ℂ) : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Filtration n :=
  (V.fiber (T.atZ x z)).F

/-- (Inverse) local monodromy over ℂ. -/
def monC (V : HodgeSystem p C.W n) : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Mat n :=
  (T.mon V.toArithmeticSystem).val.map (algebraMap ℚ ℂ)

/-- Polarized integral variation of weight `w` with a specified
limit (includes unipotence). The MHS in the `HodgeSystem` limit are LMHS
in parameter `w` (the cage coordinate, not the weight); arithmetic
transport is from tangential specialization. -/
structure Tuning (w : ℤ) (V : HodgeSystem p C.W n) (U : HodgeSystem p H n) : Prop where
  waltz : V.IntegralVariation w
  reach : T.Reach V.toArithmeticSystem U.toArithmeticSystem
  limit (x : H.Mark) : SchwarzBounds.Limit w (T.monC V) (T.flag V x) (U.fiber x)

/-- One-variable block with limit. -/
structure Block (V : HodgeSystem p C.W n) (U : HodgeSystem p H n) : Prop where
  aux : C.aux = 1
  large : C.large
  tuning : T.Tuning 0 V U
  generates : C.Generates V

end Cage.TangentialMarking

namespace HodgeSystem

/-- A realization: `X` extracted from the limit `U` of
a block `V`, trivial induced inertia action. -/
structure Seed (X : HodgeSystem p H m) {C : Cage H} (T : C.TangentialMarking) (V : HodgeSystem p C.W n)
    (U : HodgeSystem p H n) (i : Matrix n k ℚ) (q : Matrix m k ℚ) : Prop where
  block : T.Block V U
  unwinds : X.Unwinds U (T.mon V.toArithmeticSystem) i q

/-- Admission of a cusp realization. -/
def Seeded (X : HodgeSystem p H m) : Prop :=
  ∃ (C : Cage H) (T : C.TangentialMarking) (n k : FI)
    (V : HodgeSystem p C.W n) (U : HodgeSystem p H n) (i : Matrix n k ℚ) (q : Matrix m k ℚ),
    X.Seed T V U i q

variable {X : HodgeSystem p H m} {C : Cage H} {T : C.TangentialMarking} {V : HodgeSystem p C.W n}
  {U : HodgeSystem p H n} {i : Matrix n k ℚ} {q : Matrix m k ℚ}

lemma Seed.seeded (h : X.Seed T V U i q) : X.Seeded :=
  ⟨C, T, .of n, .of k, V, U, i, q, h⟩

lemma seeded_of_hidden (h : T.Block V U) (sq : X.Hidden U (T.mon V.toArithmeticSystem)) :
    X.Seeded := by
  obtain ⟨k, i, q, hu⟩ := sq
  exact ⟨C, T, .of n, k, V, U, i, q, h, hu⟩

end HodgeSystem

/-! ## Pulling back and tensoring -/

variable {J : Hall} {D : Cage J} {C C' : Cage H}

namespace Cage

/-- Maps auxiliary section to auxiliary section over `f`. -/
def AtAux (f : Hom J H) (g : Hom D.W C.W) : Prop :=
  g.comp D.originHom = C.originHom.comp f

/-- Loops can realize any punctured-line monodromy in the target. -/
def RealizesFiberLoops (g : Hom D.W C.W) : Prop :=
  ∀ (y : D.W.Pt) (γ : Path (g.pt y) (g.pt y)), C.InFiber γ →
    ∃ δ : Path y y, D.InFiber δ ∧ (δ.map g.pt.continuous).Homotopic γ

/-- Loops can realize any pair of punctured-line monodromies. -/
def Independent (g : Hom D.W C.W) (g' : Hom D.W C'.W) : Prop :=
  ∀ (y : D.W.Pt) (γ : Path (g.pt y) (g.pt y)) (γ' : Path (g'.pt y) (g'.pt y)),
    C.InFiber γ → C'.InFiber γ' →
    ∃ δ : Path y y, D.InFiber δ ∧
      (δ.map g.pt.continuous).Homotopic γ ∧
      (δ.map g'.pt.continuous).Homotopic γ'

end Cage

open Cage
open scoped Kronecker

/-- Closure portion of cusp realization.

* Dual generation follows.
* Seeds persist under any base change (Pass).
* Any two seeds can be tensored on a principal open neighborhood of any
  point. Change of punctured-line family via restriction for the first,
  and Möbius reparameterization for the second. `Under` specifies the
  maps and alignment of cusp markings (leading coefficient `a` and
  logarithmic shift `l`).
  Same extractions for each block separately; tensor of extractions for
  the tensor block.
* The `RealizesFiberLoops` and `Independent` clauses are also given
  (preservation of generation, e.g. if keeping track of chosen
  generating sections).
-/
class PolarizationDuality : Prop where
  covectors {p : ℕ} [Fact p.Prime] {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {n : Type} [DecidableEq n] [Fintype n] {V : HodgeSystem p C.W n} {U : HodgeSystem p H n} :
    T.Block V U → C.Displays V.dual
  pull {p : ℕ} [Fact p.Prime] {H J : Hall} {C : Cage H} {T : C.TangentialMarking}
    {m n k : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    [DecidableEq k] [Fintype k]
    {X : HodgeSystem p H m} {V : HodgeSystem p C.W n} {U : HodgeSystem p H n}
    {i : Matrix n k ℚ} {q : Matrix m k ℚ}
    (h : X.Seed T V U i q) (f : Pass J H) :
    ∃ (S : (C.pull f.toHom).TangentialMarking) (g : Pass (C.pull f.toHom).W C.W),
      g.toHom = C.pullHom f.toHom ∧ AtAux f.toHom g.toHom ∧ RealizesFiberLoops g.toHom ∧
      S.Under T f 1 g 0 ∧ (X.pull f).Seed S (V.pull g) (U.pull f) i q
  tensor {p : ℕ} [Fact p.Prime] {H : Hall} {C C' : Cage H}
    {T : C.TangentialMarking} {T' : C'.TangentialMarking}
    {m n k m' n' k' : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    [DecidableEq k] [Fintype k] [DecidableEq m'] [Fintype m'] [DecidableEq n']
    [Fintype n'] [DecidableEq k'] [Fintype k']
    {X : HodgeSystem p H m} {V : HodgeSystem p C.W n} {U : HodgeSystem p H n}
    {i : Matrix n k ℚ} {q : Matrix m k ℚ}
    {X' : HodgeSystem p H m'} {V' : HodgeSystem p C'.W n'} {U' : HodgeSystem p H n'}
    {i' : Matrix n' k' ℚ} {q' : Matrix m' k' ℚ}
    (h : X.Seed T V U i q) (h' : X'.Seed T' V' U' i' q') (x : H.Pt) :
    ∃ u, x u ≠ 0 ∧ ∀ {J : Hall} (f : Pass J H), IsUnit (f.ψ u) →
      ∃ (D : Cage J) (S : D.TangentialMarking) (g : Pass D.W C.W) (g' : Pass D.W C'.W)
        (a : ℚ) (l : ℂ) (Z : HodgeSystem p J n'),
        AtAux f.toHom g.toHom ∧ AtAux f.toHom g'.toHom ∧ Independent g.toHom g'.toHom ∧
        S.Under T f 1 g 0 ∧ S.Under T' f a g' l ∧
        (X.pull f).Seed S (V.pull g) (U.pull f) i q ∧
        (X'.pull f).Seed S (V'.pull g') Z i' q' ∧
        ((X.tensor X').pull f).Seed S ((V.pull g).tensor (V'.pull g'))
          ((U.pull f).tensor Z) (i ⊗ₖ i') (q ⊗ₖ q')

namespace HodgeSystem

variable {X : HodgeSystem p H m} {Y : HodgeSystem p H n}

lemma Seeded.of_sq (h : Y.Seeded) (s : X.SQ Y) : X.Seeded := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  exact seeded_of_hidden h.block (s.trans_hidden h.unwinds.hidden)

variable [PolarizationDuality]

lemma Seeded.pull (h : X.Seeded) (f : Pass J H) : (X.pull f).Seeded := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  obtain ⟨_, _, -, -, -, -, seed⟩ := PolarizationDuality.pull h f
  exact seed.seeded

lemma Seeded.tensor (h : X.Seeded) (h' : Y.Seeded) (x : H.Pt) :
    ∃ u, x u ≠ 0 ∧ ∀ {J : Hall} (f : Pass J H), IsUnit (f.ψ u) →
      ((X.tensor Y).pull f).Seeded := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := h'
  obtain ⟨u, hu, step⟩ := PolarizationDuality.tensor h h' x
  refine ⟨u, hu, fun {J} f uf => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, seed⟩ := step f uf
  exact seed.seeded

end HodgeSystem

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
