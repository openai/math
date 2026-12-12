module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-!
# Contractions that are exact on order intervals

An `IntervalContraction` preserves directed defect on each interval where
it preserves the difference in length between the endpoints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Growth

open Set

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X Y Z : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

structure IntervalContraction (F : LimitState B X → LimitState B Y) : Prop where
  D_le (x y) : (F x).D (F y) ≤ x.D y
  D_eq {a b x y} (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).D (F y) = x.D y

namespace IntervalContraction

variable {F : LimitState B X → LimitState B Y} {a b x y : LimitState B X}

lemma mono_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) : Monotone F := by
  intro x y h
  rw [LimitState.le_def]
  exact le_antisymm ((ne x y).trans_eq (LimitState.le_def.mp h)) (LimitState.D_nonneg ..)

lemma length_sub_le_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length := by
  rw [← LimitState.D_of_le h, ← LimitState.D_of_le (mono_of_nonexp ne h)]
  exact ne ..

lemma length_eq_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) :
    (F x).length - (F a).length = x.length - a.length := by
  linarith [length_sub_le_of_nonexp ne hx.1,length_sub_le_of_nonexp ne hx.2]

lemma of_inf (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊓ y) = F x ⊓ F y) : IntervalContraction F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
    rw [LimitState.D_via_inf,LimitState.D_via_inf, ← hF]
    linarith [length_eq_of_nonexp ne h hx,length_eq_of_nonexp ne h hm]

lemma of_sup (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊔ y) = F x ⊔ F y) : IntervalContraction F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
    rw [LimitState.D_via_sup,LimitState.D_via_sup, ← hF]
    linarith [length_eq_of_nonexp ne h hy,length_eq_of_nonexp ne h hm]

lemma mono (hF : IntervalContraction F) : Monotone F :=
  mono_of_nonexp hF.D_le

lemma length_sub_le (hF : IntervalContraction F) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length :=
  length_sub_le_of_nonexp hF.D_le h

lemma length_eq (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) : (F x).length - (F a).length = x.length - a.length :=
  length_eq_of_nonexp hF.D_le h hx

lemma length_sub (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length - (F y).length = x.length - y.length := by
  linarith [hF.length_eq h hx,hF.length_eq h hy]

lemma length_iff (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length = (F y).length ↔ x.length = y.length := by
  rw [← sub_eq_zero,hF.length_sub h hx hy,sub_eq_zero]

lemma le_iff (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F x ≤ F y ↔ x ≤ y := by
  rw [LimitState.le_def,hF.D_eq h hx hy, ← LimitState.le_def]

lemma injOn (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length) :
    InjOn F (Icc a b) :=
  fun _ hx _ hy e =>
    le_antisymm ((hF.le_iff h hx hy).mp e.le) ((hF.le_iff h hy hx).mp e.ge)

lemma inf (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊓ y) = F x ⊓ F y := by
  refine LimitState.eq_of_length_le (le_inf (hF.mono inf_le_left) (hF.mono inf_le_right)) ?_
  have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
  rw [LimitState.length_inf,hF.D_eq h hx hy,LimitState.D_via_inf]
  linarith [hF.length_sub h hx hm]

lemma sup (hF : IntervalContraction F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊔ y) = F x ⊔ F y := by
  symm
  refine LimitState.eq_of_length_le (sup_le (hF.mono le_sup_left) (hF.mono le_sup_right)) ?_
  have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
  rw [LimitState.length_sup,hF.D_eq h hx hy,LimitState.D_via_sup]
  linarith [hF.length_sub h hy hm]

variable {G : LimitState B Y → LimitState B Z}

lemma length_eq_comp_iff (hG : IntervalContraction G) (hF : IntervalContraction F) (h : a ≤ b) :
    (G (F b)).length - (G (F a)).length = b.length - a.length ↔
    (F b).length - (F a).length = b.length - a.length ∧
      (G (F b)).length - (G (F a)).length = (F b).length - (F a).length := by
  have := hF.length_sub_le h
  have := hG.length_sub_le (hF.mono h)
  constructor
  · intro e
    constructor <;> linarith
  · exact fun ⟨p,q⟩ => q.trans p

lemma comp (hG : IntervalContraction G) (hF : IntervalContraction F) : IntervalContraction (G ∘ F) where
  D_le x y := (hG.D_le ..).trans (hF.D_le x y)
  D_eq h hx hy := by
    obtain ⟨h₁,h₂⟩ := (hG.length_eq_comp_iff hF (hx.1.trans hx.2)).mp h
    exact (hG.D_eq h₂ ⟨hF.mono hx.1,hF.mono hx.2⟩ ⟨hF.mono hy.1,hF.mono hy.2⟩).trans
      (hF.D_eq h₁ hx hy)

end IntervalContraction

namespace LimitState

lemma intervalContraction_inf (x : LimitState B X) : IntervalContraction (· ⊓ x) :=
  IntervalContraction.of_inf (fun a b => D_inf_right _ _ _) (fun a b => by
    rw [inf_inf_inf_comm a x b x, inf_idem])

lemma intervalContraction_sup (x : LimitState B X) : IntervalContraction (· ⊔ x) :=
  IntervalContraction.of_sup (fun a b => D_sup_right _ _ _) (fun a b => by
    rw [sup_sup_sup_comm a x b x, sup_idem])

variable {e : ∀ i, X i ≃ Y i × Z i}

lemma intervalContraction_gradeQuotient (he : Tile e) : IntervalContraction (gradeQuotient (B := B) e) :=
  IntervalContraction.of_inf (D_gradeQuotient he) (gradeQuotient_inf he)

lemma intervalContraction_gradeKernel (he : Tile e) : IntervalContraction (gradeKernel (B := B) e) :=
  IntervalContraction.of_sup (D_gradeKernel he) (gradeKernel_sup he)

lemma length_sub_gradeQuotient_iff (he : Tile e) {x y : LimitState B X} (h : x ≤ y) :
    (gradeQuotient e y).length - (gradeQuotient e x).length = y.length - x.length ↔
      gradeKernel e y = gradeKernel e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeKernel_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

lemma length_sub_gradeKernel_iff (he : Tile e) {x y : LimitState B X} (h : x ≤ y) :
    (gradeKernel e y).length - (gradeKernel e x).length = y.length - x.length ↔
      gradeQuotient e y = gradeQuotient e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeQuotient_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

variable {f : ∀ i, X i → Y i}

lemma intervalContraction_forward (hf : B.QuasiAdditive f) (u : ℝ) : IntervalContraction (forward (B := B) f u) :=
  IntervalContraction.of_inf (D_forward hf u) (fun _ _ => by simp only [forward_def, ← graphQuotient_inf hf, inf_idem])

lemma intervalContraction_back (hf : B.QuasiAdditive f) (l : ℝ) : IntervalContraction (back (B := B) f l) :=
  IntervalContraction.of_sup (D_back hf l) (fun _ _ => by simp only [back_def, ← graphKernel_sup hf, sup_idem])

end LimitState
end Growth
end OAI.NumberTheory.Transcendence.Schanuel
