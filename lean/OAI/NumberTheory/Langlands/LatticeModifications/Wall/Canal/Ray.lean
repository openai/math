module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
public import OAI.NumberTheory.Langlands.AG.Rows
public import OAI.NumberTheory.Langlands.VClosed.VClosed

/-!
# Rays testing the pull of fees

A specialization consists of an extended valuation arc,
a full marked-inspector on the special datum, and the
Stone label. Centering it on a model also fixes the special
branch. We test a fee by evaluation on such arcs.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

/-- Valuation ring for testing, parameter-positive, with chosen specialization
to an algebraically closed field. -/
structure Bar (R : Roster) where
  v : ValEnv R.k
  full : VClosed v.R
  [perf : PerfectRing v.R R.p]
  t : R.Coord v.R
  nz : core.proj R.p _ t ≠ 0
  K : Type
  [field : Field K]
  [alg : Algebra R.k K]
  [ac : IsAlgClosed K]
  [perfK : PerfectRing K R.p]
  red : v.R ⟶ CommAlgCat.of R.k K
  loc : IsLocalHom red.hom
  zero : R.line.map red t = (0 : R.Coord (CommAlgCat.of R.k K))

attribute [instance] Bar.field Bar.alg Bar.ac Bar.perfK
abbrev Bar.k (b : Bar R) : R.Alg := .of R.k b.K

structure Ray (S : Shape R) (b : Bar R) where
  x : S.atlas ⊤ b.v.R
  i : Inspector S b.k
  match_x : (S.atlas ⊤).map b.red x = i.x

variable {D : Setting R} {b : Bar R}
variable {O : Layer S} {T : Trait S}

structure Here (M : Model O T) (p : Scan D O.reed) (r : Ray S b) (d : D.Stone)
    (x : M.space b.v.R) : Prop where
  time : M.flexBase.app x = b.t
  data : O.base.app (M.map.app x) = (S.forget le_top).app r.x
  pick : O.space.map b.red (M.map.app x) = (p.pick r.i d).1

variable {M : Model O T} {p : Scan D O.reed} {r : Ray S b} {d : D.Stone}
  {x : M.space b.v.R}

lemma Here.nz (h : Here M p r d x) : M.param.val x ≠ 0 := by
  change core.proj _ _ (M.flexBase.app x) ≠ 0
  rw [h.time]
  exact b.nz

def Here.val (h : Here M p r d x) : VDivR M.param →ₗ[ℝ] ℝ :=
  VDivR.eval b.v x h.nz

variable {S' : Shape R} {O' : Layer S'} {T' : Trait S'}

/-- Criterion for a transfer to attain exactly the canonical fees,
for comparisons moving along a given relation on rays. -/
def Traces (M : Model O T) (N : Model O' T')
    (p : Scan D O.reed) (q : Scan D O'.reed)
    (link : ∀ {b : Bar R}, Ray S b → Ray S' b → Prop)
    (f : VDivR N.param →ₗ[ℝ] VDivR M.param) : Prop :=
  ∀ ⦃b : Bar R⦄ ⦃r : Ray S b⦄ ⦃s d x y⦄, link r s →
    ∀ (h : Here M p r d x) (k : Here N q s d y) e,
      h.val (f e) = k.val e
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
