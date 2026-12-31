module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.TransposeT
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Leaf

/-! Pattern transport. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open HeckeLFunctions Lift
attribute [local instance low] InnerProductSpace.complexToReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P : Type} [AddCommGroup P] [Module ℝ P]

namespace Tune

open Analysis.Langlands

variable [Points k] [Points l] [HaveOmega k] [HaveOmega l]
  {e : Retag k l} {neg : Bool} (t : Tune e neg)
  {D : Display l} [IsSite D] {U : Setup D P}
  (Q : QuatStr V) (b : U.Leaf V)
  (X : (e.site D).Test)

local notation "a₀" => Voice.read t.sound Q b
local notation "Y₀" => View.obj (e.visit D) X
local notation "U₀" => e.setup U

lemma formsAt_read (x) :
    t.forms (U.dec Y₀) ((a₀).formsAt X x) = b.formsAt Y₀ (rotate neg Q x) :=
  t.sound.down_app U.family _ X

lemma square_read (x) :
    t.square (U.dec Y₀) (Square.map ((a₀).formsAt X) x) =
      Square.map (b.formsAt Y₀) (Square.map (swing neg Q).toLinearMap x) :=
  squareMap (f := (rotate neg Q).toLinearEquiv) (g := t.forms _)
    (p := (a₀).formsAt X) (q := b.formsAt Y₀) (t.formsAt_read Q b X) x

variable (h : U.family.HasPatterns (b.forms.restrictScalars ℝ))
include h

lemma array_read {w s} (hs : PSquare.Via w s) :
    t.transposeT (U.dec Y₀) (((U₀).dec X).array ((a₀).formsAt X) s) =
      (b.tensor (tick neg Q w)).app Y₀ :=
  (t.transposeT_tsq _ _).trans <|
    (congrArg _ (funext fun i => t.square_read Q b X (s i))).trans
      (h.via (hs.map (swing neg Q)) Y₀).symm

lemma patterns_read :
    (U₀).family.HasPatterns ((a₀).forms.restrictScalars ℝ) := by
  refine (PSquare.exists_reads_iff _).mpr fun s hs => Γₘ.ext fun X' => ?_
  apply (t.transposeT (U.dec ((e.visit D).obj X'))).injective
  refine (t.array_read Q b X' h hs).trans ?_
  rw [map_zero, map_zero]
  exact (map_zero _).symm

lemma tensor_read (x) :
    t.transposeT (U.dec Y₀) (((a₀).tensor x).app X) =
      (b.tensor (tick neg Q x)).app Y₀ := by
  obtain ⟨s,hs⟩ := PSquare.exists_via x
  exact (congrArg _ ((t.patterns_read Q b h).via hs X)).trans (t.array_read Q b X h hs)

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
