module

public import OAI.NumberTheory.Langlands.LatticeModifications.Last
public import OAI.NumberTheory.Langlands.LatticeModifications.RecutPost

/-! # Rotation transports strings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {z : S.Leg}

lemma uses (q : l.Quake) (s) :
    (q.tags s).Uses l.perm Witt.frob Witt.Frame.frob :=
  ⟨rfl,rfl,rfl⟩

lemma twist_injective (q : l.Quake) (s) :
    Function.Injective (q.tags s).twist :=
  (uses q s).twist_injective

lemma tag_name (q : l.Quake) (s) (j) :
    (q.tags s).tag (.inl ((q.arr s).legEquiv.symm j)) = (q.tag (.inl j)).α := by
  change (q.tag (.inl ((q.arr s).legEquiv _))).α = _
  rw [(q.arr s).legEquiv.apply_symm_apply]

open QuakeShape
namespace Rotate

variable (h : Rotate z q s q' t)

lemma stepData : h.shape.wheel.StepData Witt.frob Witt.Frame.frob (q.tags s) (q'.tags t) where
  pos := h.shape.pos
  uses := uses ..
  uses' := uses ..
  leg i := by
    obtain ⟨j,rfl⟩ := (q.arr s).legEquiv.symm.surjective i
    change (q'.tags t).tag (.inl (legMate _ _ _ _ _)) =
      (Witt.frob ^ lap _ _ _ _) ((q.tags s).tag (.inl _))
    rw [legMate_name,tag_name,tag_name,lap,(q.arr s).legEquiv.apply_symm_apply]
    split
    · rename_i e; subst j; rw [h.tag_i];rfl
    · rename_i e; rw [h.tag_leg j e,zpow_zero];rfl
  aux i := congrArg Tag.α (h.tag_aux i)

lemma rolls_turn (x : (q.tags s).Framed) :
    Rolls z x.string ((h.stepData.framed x) : (q'.tags t).Framed).string := by
  let y : (q'.tags t).Framed := h.stepData.framed x
  have aux (j) : y.string.aux j = x.string.aux j := by
    change y.string.post (.inr j) = x.string.post (.inr j)
    rw [Tags.Framed.string_post,Tags.Framed.string_post]
    exact congrArg _ (h.stepData.post_aux x j)
  have lap' j :
      h.shape.wheel.k ((q.arr s).legEquiv.symm j) = (by classical exact if j=z then 1 else 0) := by
    classical
    simp [lap]
  classical
  have e j : h.shape.wheel.e ((q.arr s).legEquiv.symm j) = (q'.arr t).legEquiv.symm j :=
    legMate_name j
  have a := h.stepData.one x ((q.arr s).legEquiv.symm z) (by rw [lap',ite_eq_left rfl])
  have b j (hj : j ≠ z) := h.stepData.steady x ((q.arr s).legEquiv.symm j) (by rw [lap',ite_eq_right hj])
  rw [e] at a
  refine ⟨a.1,a.2,?_,?_,aux⟩
  · intro j hj; specialize b j hj; rw [e] at b; exact b.1
  · intro j hj; specialize b j hj; rw [e] at b; exact b.2

include h

lemma forth (x : q.String s) : ∃ y : q'.String t, Rolls z x y := by
  obtain ⟨x,rfl⟩ := Tags.Framed.string_surjective x
  exact ⟨_,h.rolls_turn x⟩

lemma back (y : q'.String t) : ∃ x : q.String s, Rolls z x y := by
  obtain ⟨y,rfl⟩ := Tags.Framed.string_surjective y
  have h' := h.rolls_turn (h.stepData.symm.framed y)
  erw [h.stepData.right] at h'
  exact ⟨_,h'⟩

end Rotate

lemma ext_io (z : S.Leg) {x y : q.String s} (p : ∀ i, inlet x i = inlet y i)
    (r : ∀ i, outlet x i = outlet y i) (a : ∀ i, x.aux i = y.aux i) :
    x = y := by
  refine Tags.String.ext (funext ?_) (funext a)
  have w (i : (q.profile s).Leg) :
      x.lat i.castSucc = y.lat i.castSucc ∧ x.lat i.succ = y.lat i.succ := by
    obtain ⟨j,rfl⟩ := (q.arr s).legEquiv.symm.surjective i
    exact ⟨p j,r j⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (w ⟨0,((q.arr s).legEquiv.symm z).pos⟩).1
  | succ i => exact (w i).2

namespace Rolls

variable {x : q.String s} {y : q'.String t} (h : Rolls z x y)
include h

lemma unique {y' : q'.String t} (h' : Rolls z x y') : y = y' := by
  apply ext_io z
  · intro i
    by_cases e : i=z
    · rw [e,h.prev_i,h'.prev_i]
    · rw [h.prev_leg i e,h'.prev_leg i e]
  · intro i
    by_cases e : i=z
    · rw [e,h.post_i,h'.post_i]
    · rw [h.post_leg i e,h'.post_leg i e]
  · intro j; rw [h.aux,h'.aux]

lemma inj {x' : q.String s} (h' : Rolls z x' y) : x = x' := by
  apply ext_io z
  · intro i
    by_cases e : i=z
    · apply twist_injective q s; rw [e,← h.prev_i,← h'.prev_i]
    · rw [← h.prev_leg i e,← h'.prev_leg i e]
  · intro i
    by_cases e : i=z
    · apply twist_injective q s; rw [e,← h.post_i,← h'.post_i]
    · rw [← h.post_leg i e,← h'.post_leg i e]
  · intro j; erw [← h.aux,← h'.aux]

end Rolls

def Rotate.equiv (h : Rotate z q s q' t) : q.String s ≃ q'.String t where
  toFun x := (h.forth x).choose
  invFun y := (h.back y).choose
  left_inv x := (h.back _).choose_spec.inj (h.forth x).choose_spec
  right_inv y := (h.forth _).choose_spec.unique (h.back y).choose_spec

lemma Rotate.rolls_equiv (h : Rotate z q s q' t) (x : q.String s) :
    Rolls z x (h.equiv x) := (h.forth x).choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
