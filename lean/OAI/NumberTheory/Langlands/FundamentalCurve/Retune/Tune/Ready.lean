module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Pattern
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Lifted

/-! Readiness and global lift. -/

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
variable [Points k] [Points l] [HaveOmega k] [HaveOmega l]
  {e : Retag k l} {neg : Bool} (t : Tune e neg)
  {D : Display l} [IsSite D] {U : Setup D P}
  (Q : QuatStr V) (b : U.Leaf V)
  (X : (e.site D).Test)

local notation "a₀" => Voice.read t.sound Q b
local notation "Y₀" => View.obj (e.visit D) X
local notation "U₀" => e.setup U
variable [Lattice P]

lemma left_read (h : U.family.HasPatterns (b.forms.restrictScalars ℝ)) (x) :
    t.left U X (((a₀).tensor x).app X) = (b.tensor (tick neg Q x)).app Y₀ :=
  t.tensor_read Q b X h x

lemma right_read (x) :
    right U X (((a₀).emit x).app X) = (b.emit (slot neg Q x)).app Y₀ :=
  dDown_app e U.family (b.emit _) X

lemma ready (h : b.Ready Y₀) : (a₀).Ready X where
  patterns := t.patterns_read Q b h.patterns
  reaches Z := by
    obtain ⟨f⟩ := h.reaches ((e.visit D).obj Z)
    exact ⟨f⟩
  localLift x p := by
    obtain ⟨y,hy⟩ := h.localLift (tick neg Q x) p
    obtain ⟨z,rfl⟩ := (right U X).surjective y
    refine ⟨z,(t.presented U X ..).mpr ?_⟩
    rwa [left_read _ _ _ _ h.patterns]
  presented {x} hx := by
    rw [t.presented U X, right_read, left_read _ _ _ _ h.patterns]
    exact h.presented (a := slot neg Q x) hx

/-- Comparison of the leaf lifts themselves, on global sections. -/
lemma global_read (h : U.family.HasPatterns (b.forms.restrictScalars ℝ)) (x) (y : Γₘ U.ds) :
    (U₀).ext.Global ((a₀).label x) (dDown e U.family y) ↔
      U.ext.Global (b.label (slot neg Q x)) y := by
  unfold Extension.Global
  refine all_of (e.visit_reindex D).obj.2 fun Z => ?_
  rw [Setup.Leaf.label_apply, Setup.Leaf.label_apply]
  dsimp only
  rw [t.lifted U Z, left_read _ _ _ _ h]
  have : right U Z ((dDown e U.family y).app Z) = y.app ((e.visit D).obj Z) :=
    dDown_app e U.family y Z
  exact iff_of_eq (congrArg _ this)

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
