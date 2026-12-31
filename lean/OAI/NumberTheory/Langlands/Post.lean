module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Frame motion by tensor maps

Arithmetic extension operations for the frame data. Degree preservation
is not required here. Spectator identifications are parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

variable {R S : Arith} (m : AddMap R S)

abbrev PreservesRank : Prop := ∀ X, S.rank (m.g X) = R.rank X

variable (hr : m.PreservesRank)

/-- Rank hom on generic cuts of bundles. -/
def cutRankHom (A : R.B) :
    RankHom (Sb (R.gen A)) (Sb (S.gen (m.bundleAF A))) where
  toFun := m.g.sub
  map_bot' := m.g.sub_bot
  map_top' := m.g.sub_top
  map_sup' := m.exactG.sub_sup
  map_inf' := m.exactG.sub_inf
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := by
    rw [one_mul]
    change S.rank (m.g.sub p).obj = R.rank p.obj
    rw [← S.rank_iso (m.exactG.leftExact.objComp_isIso p).iso]
    exact hr _

theorem cutRankHom_apply (A : R.B) (p : Sb (R.gen A)) : m.cutRankHom hr A p = m.g.sub p :=
  rfl

@[simp] theorem cutRankHom_scale (A : R.B) : (m.cutRankHom hr A).scale = 1 := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

variable {R S : Arith} {Y : Type} [MeasurableSpace Y]
  {A B : R.B} {A' B' : S.B}

def postLabel (m : AddMap R S) (hr : m.PreservesRank)
    (y : Label A Y) : Label (m.bundleAF A) Y :=
  y.push (m.cutRankHom hr A)

variable (m : TMap R S) (hr : m.PreservesRank)

def postPairIso (i : IsoA (m.bundleAF A) A') (j : IsoA (m.bundleAF B) B') :
    IsoA (m.bundleAF (A ⊗ₒ B)) (A' ⊗ₒ B') :=
  (m.bundleT.mul A B).symm.trans (i.tensor j)

def postPair (i : IsoA (m.bundleAF A) A') (j : IsoA (m.bundleAF B) B')
    (y : Label (A ⊗ₒ B) Y) : Label (A' ⊗ₒ B') Y :=
  (postLabel m.toAddMap hr y).iso (postPairIso m i j)

namespace FramedList

variable [Division] {P : R.B} {Q : S.B} {d : Type} [Fintype d]
  (F : FramedList P d Y)

def post (i : IsoA (m.bundleAF P) Q) :
    FramedList Q d Y where
  A := F.A.post m.bundleAF
  m := postPair m hr (.refl _) i F.m

/-- Same spectator, isomorphic families. -/
def IsIso (F' : FramedList P d Y) : Prop :=
  ∃ i : (w : Width d) → IsoA (F.A w) (F'.A w),
    F.A.Natural F'.A Set.univ (fun w => (i w).hom) ∧
    F.m.iso ((i 0).tensor (.refl P)) = F'.m

end FramedList

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

