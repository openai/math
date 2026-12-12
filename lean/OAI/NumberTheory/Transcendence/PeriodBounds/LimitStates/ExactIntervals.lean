module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Transport

/-!
# Exact intervals for D-contractions

A `Joint` is a contraction in directed defect D which is exact on
intervals where it preserves length gain. These compose. In particular,
any D-contraction respecting one of ∨ or ∧ is a Joint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

variable [Digit]

open LimitStates
open scoped Alphabet

namespace LimitStates

open Set

variable {ι : Type*} {B : Batch ι} [Arena.Facts]
variable {X Y Z : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

structure Joint (F : Obj B X → Obj B Y) : Prop where
  D_le (x y) : (F x).D (F y) ≤ x.D y
  D_eq {a b x y} (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).D (F y) = x.D y

namespace Joint

variable {F : Obj B X → Obj B Y} {a b x y : Obj B X}

lemma mono_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) : Monotone F := by
  intro x y h
  rw [Obj.le_def]
  exact le_antisymm ((ne x y).trans_eq (Obj.le_def.mp h)) (Obj.D_nonneg ..)

lemma length_sub_le_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length := by
  rw [← Obj.D_of_le h, ← Obj.D_of_le (mono_of_nonexp ne h)]
  exact ne ..

lemma length_eq_of_nonexp (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) :
    (F x).length - (F a).length = x.length - a.length := by
  linarith [length_sub_le_of_nonexp ne hx.1,length_sub_le_of_nonexp ne hx.2]

lemma of_inf (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊓ y) = F x ⊓ F y) : Joint F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
    rw [Obj.D_via_inf,Obj.D_via_inf, ← hF]
    linarith [length_eq_of_nonexp ne h hx,length_eq_of_nonexp ne h hm]

lemma of_sup (ne : ∀ x y, (F x).D (F y) ≤ x.D y)
    (hF : ∀ x y, F (x ⊔ y) = F x ⊔ F y) : Joint F where
  D_le := ne
  D_eq {a b x y} h hx hy := by
    have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
    rw [Obj.D_via_sup,Obj.D_via_sup, ← hF]
    linarith [length_eq_of_nonexp ne h hy,length_eq_of_nonexp ne h hm]

lemma mono (hF : Joint F) : Monotone F :=
  mono_of_nonexp hF.D_le

lemma length_sub_le (hF : Joint F) (h : a ≤ b) :
    (F b).length - (F a).length ≤ b.length - a.length :=
  length_sub_le_of_nonexp hF.D_le h

lemma length_eq (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) : (F x).length - (F a).length = x.length - a.length :=
  length_eq_of_nonexp hF.D_le h hx

lemma length_sub (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length - (F y).length = x.length - y.length := by
  linarith [hF.length_eq h hx,hF.length_eq h hy]

lemma length_iff (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (F x).length = (F y).length ↔ x.length = y.length := by
  rw [← sub_eq_zero,hF.length_sub h hx hy,sub_eq_zero]

lemma le_iff (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F x ≤ F y ↔ x ≤ y := by
  rw [Obj.le_def,hF.D_eq h hx hy, ← Obj.le_def]

lemma injOn (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length) :
    InjOn F (Icc a b) :=
  fun _ hx _ hy e =>
    le_antisymm ((hF.le_iff h hx hy).mp e.le) ((hF.le_iff h hy hx).mp e.ge)

lemma inf (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊓ y) = F x ⊓ F y := by
  refine Obj.eq_of_length_le (le_inf (hF.mono inf_le_left) (hF.mono inf_le_right)) ?_
  have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
  rw [Obj.length_inf,hF.D_eq h hx hy,Obj.D_via_inf]
  linarith [hF.length_sub h hx hm]

lemma sup (hF : Joint F) (h : (F b).length - (F a).length = b.length - a.length)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊔ y) = F x ⊔ F y := by
  symm
  refine Obj.eq_of_length_le (sup_le (hF.mono le_sup_left) (hF.mono le_sup_right)) ?_
  have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
  rw [Obj.length_sup,hF.D_eq h hx hy,Obj.D_via_sup]
  linarith [hF.length_sub h hy hm]

variable {G : Obj B Y → Obj B Z}

lemma length_eq_comp_iff (hG : Joint G) (hF : Joint F) (h : a ≤ b) :
    (G (F b)).length - (G (F a)).length = b.length - a.length ↔
    (F b).length - (F a).length = b.length - a.length ∧
      (G (F b)).length - (G (F a)).length = (F b).length - (F a).length := by
  have := hF.length_sub_le h
  have := hG.length_sub_le (hF.mono h)
  constructor
  · intro e
    constructor <;> linarith
  · exact fun ⟨p,q⟩ => q.trans p

lemma comp (hG : Joint G) (hF : Joint F) : Joint (G ∘ F) where
  D_le x y := (hG.D_le ..).trans (hF.D_le x y)
  D_eq h hx hy := by
    obtain ⟨h₁,h₂⟩ := (hG.length_eq_comp_iff hF (hx.1.trans hx.2)).mp h
    exact (hG.D_eq h₂ ⟨hF.mono hx.1,hF.mono hx.2⟩ ⟨hF.mono hy.1,hF.mono hy.2⟩).trans
      (hF.D_eq h₁ hx hy)

end Joint

namespace Obj

lemma joint_inf (x : Obj B X) : Joint (· ⊓ x) :=
  Joint.of_inf (fun a b => D_inf_right _ _ _) (fun a b => by
    rw [inf_inf_inf_comm a x b x, inf_idem])

lemma joint_sup (x : Obj B X) : Joint (· ⊔ x) :=
  Joint.of_sup (fun a b => D_sup_right _ _ _) (fun a b => by
    rw [sup_sup_sup_comm a x b x, sup_idem])

variable {e : ∀ i, X i ≃ Y i × Z i}

lemma joint_gradeQ (he : Tile e) : Joint (gradeQ (B := B) e) :=
  Joint.of_inf (D_gradeQ he) (gradeQ_inf he)

lemma joint_gradeK (he : Tile e) : Joint (gradeK (B := B) e) :=
  Joint.of_sup (D_gradeK he) (gradeK_sup he)

lemma length_sub_gradeQ_iff (he : Tile e) {x y : Obj B X} (h : x ≤ y) :
    (gradeQ e y).length - (gradeQ e x).length = y.length - x.length ↔
      gradeK e y = gradeK e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeK_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

lemma length_sub_gradeK_iff (he : Tile e) {x y : Obj B X} (h : x ≤ y) :
    (gradeK e y).length - (gradeK e x).length = y.length - x.length ↔
      gradeQ e y = gradeQ e x := by
  have := length_grade he x
  have := length_grade he y
  constructor
  · intro h'
    exact (eq_of_length_le (gradeQ_mono he h) (by linarith)).symm
  · intro h'
    linarith [congrArg length h']

variable {f : ∀ i, X i → Y i}

lemma joint_forward (hf : B.QuasiAdditive f) (u : ℝ) : Joint (forward (B := B) f u) :=
  Joint.of_inf (D_forward hf u) (fun _ _ => by simp only [forward_def, ← boxQ_inf hf, inf_idem])

lemma joint_back (hf : B.QuasiAdditive f) (l : ℝ) : Joint (back (B := B) f l) :=
  Joint.of_sup (D_back hf l) (fun _ _ => by simp only [back_def, ← boxK_sup hf, sup_idem])

end Obj
end LimitStates
end OAI.NumberTheory.Transcendence.PeriodBounds
