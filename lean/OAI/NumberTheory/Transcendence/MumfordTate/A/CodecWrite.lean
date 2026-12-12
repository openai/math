module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecPresentation
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometryProof
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRun
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Writing expression presentations (inverse direction of `Read`)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups Deep
open GeoExpr

variable (pp : PP)

/-- Return expression and frame codes. -/
def present {K : IntermediateField ℚ ℂ}
    {n : Type} [DecidableEq n] [Fintype n]
    (l : Label n) (X : Sys K n) : ETask :=
  SOME e : Expr K (.of l), ensureE (e.Fits pp X) (e.input.task ∧ₑ (e.frames pp X).task)

def writer : SysData := fun _ _ n _ _ _ X =>
  SOME l : Label n, getE l ∧ₑ present pp l X

lemma present_quot :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI)
      (X : Sys K i) (Y : Sys K j) (b : Matrix j i ℚ) (_ : Epi X Y b),
      getE b ⟶ₑ dRMat X Y b ⟶ₑ writer pp K X ⟶ₑ INPUT l, present pp l Y) := by
  eff_intro K _ i j X Y b hb _ _ w l
  eff_obtain k (w') := w
  eff_obtain e he := w' eff_snd
  eff_use .quot e b
  eff_split
  · eff_split
    · rw [Expr.input, Expr.tag]
      eff_apply can_pair
      · eff
      eff_apply can_pair
      · eff
      eff_apply can_pair
      · eff
      eff_apply encode (getE b) <;> eff
    · rw [Expr.frames, task_provide]
      eff_use X
      rw [task_require]
      eff_split
      · eff_apply can_pair
        · eff
        eff_apply encode (dRMat X Y b)
        · unfold dRMat Expr.dRMat
          eff
        eff
      · exact ⟨he,hb⟩
  · exact ⟨_,he,hb⟩

lemma present_sub :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i j : EFI)
      (X : Sys K i) (Y : Sys K j) (b : Matrix i j ℚ) (_ : Mono Y X b),
      getE b ⟶ₑ dRMat Y X b ⟶ₑ writer pp K X ⟶ₑ INPUT l, present pp l Y) := by
  eff_intro K _ i j X Y b hb _ _ w l
  eff_obtain k (w') := w
  eff_obtain e he := w' eff_snd
  eff_use .sub e b
  eff_split
  · eff_split
    · rw [Expr.input, Expr.tag]
      eff_apply can_pair
      · eff
      eff_apply can_pair
      · eff
      eff_apply can_pair
      · eff
      eff_apply encode (getE b) <;> eff
    · rw [Expr.frames, task_provide]
      eff_use X
      rw [task_require]
      eff_split
      · eff_apply can_pair
        · eff
        eff_apply encode (dRMat Y X b)
        · unfold dRMat Expr.dRMat
          eff
        eff
      · exact ⟨he,hb⟩
  · exact ⟨_,he,hb⟩

set_option maxHeartbeats 600000 in
lemma tensor_writer : SysTensorEff (writer pp) where
  unit := by
    eff_intro K _ _
    eff_use .unit
    eff_split
    · eff
    eff_use .unit
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames, task_require]
      eff_split
      · eff
      eff_split
      · eff
      · rfl
    · rfl
  sum := by
    eff_intro K _ i j X Y _ _ _ u v
    eff_obtain k (s) := u
    eff_obtain e he := s eff_snd
    eff_obtain l (t) := v
    eff_obtain f hf := t eff_snd
    eff_use k.sum l
    eff_split
    · eff
    eff_use e.sum f
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames]
      eff_split
      · eff
      simp only [task_provide, task_require]
      eff_use X
      eff_use Y
      eff_split
      · eff
      · exact ⟨he,hf,rfl⟩
    · exact ⟨_,_,he,hf,rfl⟩
  tens := by
    eff_intro K _ i j X Y _ _ _ u v
    eff_obtain k (s) := u
    eff_obtain e he := s eff_snd
    eff_obtain l (t) := v
    eff_obtain f hf := t eff_snd
    eff_use k.prod l
    eff_split
    · eff
    eff_use e.tens f
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames]
      eff_split
      · eff
      simp only [task_provide, task_require]
      eff_use X
      eff_use Y
      eff_split
      · eff
      · exact ⟨he,hf,rfl⟩
    · exact ⟨_,_,he,hf,rfl⟩
  dual := by
    eff_intro K _ i X _ _ u
    eff_obtain k (s) := u
    eff_obtain e he := s eff_snd
    eff_use k
    eff_split
    · eff
    eff_use e.dual
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames]
      eff_split
      · eff
      simp only [task_provide, task_require]
      eff_use X
      eff_split
      · eff
      · exact ⟨he,rfl⟩
    · exact ⟨_,he,rfl⟩
  sub := by
    eff_intro K _ i j X Y b hb _ _ _ _ _ _
    eff_obtain l := can_make_label j
    · eff
    eff_use l
    eff_split
    · eff
    eff_apply (present_sub pp) K i j X Y b hb
    all_goals eff
  quot := by
    eff_intro K _ i j X Y b hb _ _ _ _ _ _
    eff_obtain l := can_make_label j
    · eff
    eff_use l
    eff_split
    · eff
    eff_apply (present_quot pp) K i j X Y b hb
    all_goals eff

lemma cell_payload :
    Can (EFIELDFMT R cf, ALL [Algebra R ℂ] (K : IntermediateField ℚ ℂ) (i : EFI)
      (X : Sys K i),
      cellSeed pp (algebraMap R ℂ) K X ⟶ₑ INPUT l : Label i,
        SOME (A : Object R) (r : A.Frames i), ensureE (X = r.sys pp K)
          (.object cf A ∧ₙ .bases cf A.label l r).task) := by
  eff_intro R _ _ cf _ _ _ K i X h l
  eff_obtain A d r (w) := h
  eff_obtain he := w eff_snd eff_snd
  eff_have : cellData A.obj
  · eff_apply w eff_fst
  eff_obtain k := can_make_label A.obj.ι
  · eff
  eff_use ⟨A.obj, k, d⟩
  eff_use r
  eff_split
  · eff_change ((.cell cf k ∧ₙ .int d) ∧ₙ .bases cf k l r).task
    eff_apply encode ((cellData A.obj ∧ₑ getE d) ∧ₑ frameData r) <;> eff
  · exact he

lemma tate_writer :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      writer pp K (tateSys.base bot_le)) := by
  eff_intro K _
  eff_use .unit
  eff_split
  · eff
  eff_use .tate
  eff_split
  · rw [Expr.input, Expr.tag, Expr.frames, task_require]
    eff_split
    · eff
    eff_split
    · eff
    · rfl
  · rfl

open MatrixApprox

lemma present_tate [GeneratorInput] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i : EFI) (e : Unit ≃ i),
      nfData K ⟶ₑ INPUT l,
        present pp l (((tateSys.base bot_le).reindex e) : Sys K i)) := by
  eff_intro K _ i e _ l
  eff_have := GeneratorInput.base K
  · eff
  have he : ∀ a b, a = e b := by
    intro a b
    exact (e.right_inv a).symm.trans (congrArg e (Subsingleton.elim ..))
  eff_apply (present_quot pp) K (.of Unit) i (tateSys.base bot_le) _ (basisMap ℚ e)
  · unfold Epi
    rw [basisMap_map]
    exact ⟨RSys.isHom_reindex _ _, (mbij_basisMap e).2⟩
  · eff_via of fun _ _ => 1
    · eff
    · ext; rw [basisMap_apply, ite_eq_left (he ..)]; rfl
  · eff_use basisMap K e
    · eff_via of fun _ _ => 1
      · eff
      · ext; rw [basisMap_apply, ite_eq_left (he ..)]; rfl
    · rw [basisMap_map, basisMap_map, RSys.dR_reindex]
  · eff_apply tate_writer
  · eff

lemma writer_seed [GeneratorInput] : SysReduction (geoSeed pp) (writer pp) := by
  unfold SysReduction
  eff_intro K _ n _ _ _ X _ _ w
  eff_have := GeneratorInput.base K
  · eff
  eff_obtain l := can_make_label n
  · eff
  eff_use l
  eff_split
  · eff
  eff_obtain t (p) := w
  eff_have r := p eff_snd
  eff_cases ht0 : t = 0
  · eff
  · rw [ite_eq_left ht0] at r
    eff_obtain A f he := (cell_payload pp) ℚ .rat K (.of n) X l
    · eff
    · eff
    · eff
    · eff
    eff_use .rat A f
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames, task_require]
      eff_split
      · eff
      eff_split
      · eff
      · exact he
    · exact he
  rw [ite_eq_right ht0] at r
  eff_cases ht1 : t = 1
  · eff
  · rw [ite_eq_left ht1] at r
    eff_obtain A f he := (cell_payload pp) K .coeff K (.of n) X l
    · eff
    · eff
    · eff
    · eff
    eff_use .cell A f
    eff_split
    · rw [Expr.input, Expr.tag, Expr.frames, task_require]
      eff_split
      · eff
      eff_split
      · eff
      · exact he
    · exact he
  rw [ite_eq_right ht1] at r
  eff_obtain he := r
  obtain ⟨e,rfl⟩ := he
  eff_apply (present_tate pp) K (.of n) <;> eff

lemma writer_presentation [GeneratorInput] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i : EFI) (X : Sys K i),
      nfData K ⟶ₑ made (geoSeed pp) K X ⟶ₑ INPUT l, (presentation pp l X).task) := by
  eff_intro K _ i X _ _ l
  eff_have := GeneratorInput.base K
  · eff
  eff_have := can_label_finData _ l
  · eff
  eff_obtain e he := (present_quot pp) K i i X X 1 _ l
  · simp [Epi]
    exact ⟨RSys.isHom_id _, fun y => ⟨y,by simp⟩⟩
  · eff
  · eff_use 1
    · eff
    · simp only [Matrix.map_one (algebraMap K ℂ) (map_zero _) (map_one _),
        Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _), RSys.dR_one]
  · eff_apply (GeoExpr.reduction (tensor_writer pp) (writer_seed pp)).can
    all_goals eff
  · eff
  simp only [presentation, task_provide, task_require]
  eff_use e
  eff_split
  · eff
  · exact he

end OAI.NumberTheory.Transcendence.Effective.Codec
