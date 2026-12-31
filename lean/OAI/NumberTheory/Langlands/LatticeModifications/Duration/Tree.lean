module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.LMS.Sections
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Pile

/-!
# Tensor over a word (for LMS)

Fixed bracketing suffices: later compatibility with the generic
rectangle is by induction over this tree, using that the generic
tuck already has the coherence properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

variable {ι : Type} [DecidableEq ι]

inductive Tree : Finset ι → Type
  | nil : Tree ∅
  | single (i : ι) : Tree {i}
  | cat {a b c} (h : CatWords a b c) : Tree a → Tree b → Tree c

lemma exists_tree (a : Finset ι) : Nonempty (Tree a) := by
  induction a using Finset.induction_on with
  | empty => exact ⟨.nil⟩
  | @insert i a hi ih =>
    obtain ⟨t⟩ := ih
    exact ⟨.cat ⟨by simpa, by simp⟩ (.single i) t⟩

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
  (J : SGFun K.groupoid (Row.core C))
  {S : LMS C} {κ : ι → Lab K}

/-- Tensor, reindexing by groupoid structure and canonical gates. -/
def fold (x : ∀ i, S (J.row (κ i))) {a} (t : Tree a) :
    S (J.row (stack κ a)) :=
  match t with
  | .nil => 0
  | .single i => S.act (J.iso (stack.single κ i).symm) (x i)
  | .cat h l r =>
    S.act (J.iso (stack.merge κ h)) <|
      S.act (J.mulIso ..) (S.mul (fold x l) (fold x r))

def batch (x : ∀ i, S (J.row (κ i))) (a : Finset ι) :=
  fold J x (exists_tree a).some

variable {A B : Row C}

lemma act_bound {x : S A} (e : A.Iso B) (hx : IsScalarBound 0 x) :
    IsScalarBound 0 (S.act e x) := by
  obtain ⟨s,l,r⟩ := hx
  exact ⟨s, by simpa [S.act_shift] using S.act_mono e l, by simpa [S.act_shift] using S.act_mono e r⟩

lemma mul_bound {x : S A} {y : S B} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.mul x y) := by
  obtain ⟨s,l,r⟩ := hx
  obtain ⟨t,u,v⟩ := hy
  have hl := S.mul_mono l u
  have hr := S.mul_mono r v
  rw [S.shift_mul, S.mul_shift, S.mul_zero_zero, shift_shift] at hl hr
  exact .of_le hl hr

lemma fold_bound (x : ∀ i, S (J.row (κ i))) (h : ∀ i, IsScalarBound 0 (x i))
    {a} (t : Tree a) :
    IsScalarBound 0 (fold J x t) := by
  induction t with
  | nil => rw [fold]
  | single i => rw [fold]; exact act_bound _ (h i)
  | cat _ _ _ ih jh =>
    rw [fold]
    exact act_bound _ (act_bound _ (mul_bound ih jh))

lemma batch_bound (x : ∀ i, S (J.row (κ i))) (h : ∀ i, IsScalarBound 0 (x i)) (a) :
    IsScalarBound 0 (batch J x a) :=
  fold_bound _ _ h _

lemma clip_bound (x : S A) (b) : IsScalarBound 0 (clip 0 x b) := by
  unfold clip
  apply IsScalarBound.of_mem ((IsScalarBound.refl 0).shift (-b))
    (((IsScalarBound.refl 0).shift (-b)).sup (.refl _)) le_sup_left
  exact sup_le_sup_left inf_le_right _

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {L : Ω → LMS C}
  (s : S.Sections μ L)

omit [DecidableEq ι] in
lemma pile_bound (x : ι → S A) (hx : ∀ i, IsScalarBound 0 (x i)) (a) :
    IsScalarBound 0 (pile 0 a x) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [pile_empty]
  | @insert _ _ h ih => rw [pile_insert _ h]; exact (hx _).sup ih

omit [DecidableEq ι] in
lemma choosePile_bound (x : ι → S A) (hx : ∀ i, IsScalarBound 0 (x i)) (a b) :
    IsScalarBound 0 (choosePile 0 a x b) :=
  pile_bound _ (fun i => ((hx i).shift _).sup (.refl _)) _

omit [DecidableEq ι] in
lemma rep_choosePile (hs : s.AllBounded)
    (x : ι → S A) (hx : ∀ i, IsScalarBound 0 (x i)) (a b) (e : Ω) :
    s.rep (choosePile 0 a x b) e =
      choosePile 0 a (fun i => s.rep (x i) e) b := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [choosePile, choosePile, pile_empty, pile_empty, s.rep_zero_exact]
  | @insert i a hi ih =>
    have hg := hs (hx i)
    have hl := hg.shift (b i)
    have hz := s.good_zero A
    simp only [choosePile, pile_insert _ hi]
    change s.rep ((shift (x i) (b i) ⊔ 0) ⊔ choosePile 0 a x b) e = _
    rw [(hl.sup hz).rep_sup (hs (choosePile_bound x hx a b)), hl.rep_sup hz,
      ih, hg.rep_shift, s.rep_zero_exact]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
