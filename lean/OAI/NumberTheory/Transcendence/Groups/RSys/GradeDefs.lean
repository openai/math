module

public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum

/-!
# Pure part and associated graded

For systems with good weights (see `WeightDefs`).

A group-theoretic characterization via the unipotent radical of
the system group: see `GradeTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (h : HT → I)

/-- Direct sum of pure objects. -/
def Semipure : Prop :=
  ∃ (t : FI) (a : t → FI) (Z : ∀ i, RSys K I (a i)), X.Isomorphic (iSum Z) ∧
    ∀ i, ∃ w, (Z i).PureWeight h w

/-- For a tensor subcategory, its pure part: direct sums of pure objects
in the category. (All summands are subquotients.) -/
def Pred.purePart (p : Pred K I) (h : HT → I) : Pred K I :=
  fun _ _ _ X => p X ∧ X.Semipure h

/-- `Y` is the associated graded piece `gr_w^W X`, expressed by a
subobject with vector space `W w` and a quotient with kernel `W (w-1)`. -/
def WeightQuot (w : ℤ) (Y : RSys K I m) : Prop :=
  ∃ (a : FI) (Z : RSys K I a), ∃ f g,
    Z.IsHom X f ∧ Function.Injective f.mulVec ∧ f.mulVecLin.range = X.W h w ∧
    Z.IsHom Y g ∧ Function.Surjective g.mulVec ∧
      g.mulVecLin.ker = (X.W h (w - 1)).comap f.mulVecLin

/-- `Y` is `gr^W X` (up to isomorphism): the direct sum of the graded
pieces. May omit zero pieces. -/
def IsGrade (Y : RSys K I m) : Prop :=
  ∃ (S : Finset ℤ) (a : S → FI) (Z : ∀ w : S, RSys K I (a w)),
    (∀ w : S, X.WeightQuot h w (Z w)) ∧ Y.Isomorphic (iSum Z) ∧
      ∀ w ∉ S, X.W h (w - 1) = X.W h w

variable {X h} {Y : RSys K I m} {w : ℤ}

lemma WeightQuot.subquotient (hY : X.WeightQuot h w Y) : Y.Subquotient X := by
  obtain ⟨_, _, _, _, f, hi, -, g, hs, -⟩ := hY
  exact .of_mono_epi f hi g hs

lemma IsGrade.generatedBy (hY : X.IsGrade h Y) : Y.GeneratedBy X := by
  obtain ⟨_, _, _, he, hY, -⟩ := hY
  exact hY.generatedBy.trans (.iSum fun i => (he i).subquotient.generatedBy)

lemma Semipure.of_isomorphic (hY : Y.Semipure h) (he : X.Isomorphic Y) :
    X.Semipure h := by
  obtain ⟨_, _, _, hi, hY⟩ := hY
  exact ⟨_, _, _, he.trans hi, hY⟩

lemma Pred.purePart_iff {p : Pred K I} : p.purePart h X ↔ p X ∧ X.Semipure h := Iff.rfl

lemma Pred.purePart_le (p : Pred K I) (h : HT → I) : p.purePart h ≤ p :=
  fun _ _ _ _ hX => hX.1

lemma Pred.inf_purePart_of_le {p q : Pred K I} (h : HT → I) (hle : p ≤ q) :
    p ⊓ q.purePart h = p.purePart h := by
  apply le_antisymm
  · exact fun _ _ _ _ hX => ⟨hX.1, hX.2.2⟩
  · exact fun _ _ _ _ hX => ⟨hX.1, apply_le hle hX.1, hX.2⟩

lemma Pred.mono_purePart {p q : Pred K I} (h : HT → I) (hle : p ≤ q) :
    p.purePart h ≤ q.purePart h :=
  fun _ _ _ _ hX => ⟨apply_le hle hX.1, hX.2⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
