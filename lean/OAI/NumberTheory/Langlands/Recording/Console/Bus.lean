module

public import OAI.NumberTheory.Langlands.Recording.Console.Cue
public import OAI.NumberTheory.Langlands.Recording.Read
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.SbDist

/-! The PP reading of a cue and its behavior under plugging. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C} [Abel C]

def Cue.report (u : Cue X Y A) : A.Relations :=
  fun i j => (bip.lift (u.p i j) (u.q i j)).push (u.g i j).ker

namespace Plug

open CategoryTheory.Langlands

variable (a : Plug A W A') (R : A.Relations) (i j : I)

def pair2 : IsoA (bip (A.pair i j) (A.pair i j) ⊗ₒ W.pair i j)
    (bip (A'.pair i j) (A'.pair i j)) :=
  ((tRight _).bipIso ..).trans (bip.iso (a.pair i j).symm (a.pair i j).symm)

omit [Abel C] in
theorem first : (tRight _).Carries (a.pair2 i j) (a.pair i j).symm bip.fst bip.fst := by
  simp [AF.Carries,pair2,bip.iso]

omit [Abel C] in
theorem second : (tRight _).Carries (a.pair2 i j) (a.pair i j).symm bip.snd bip.snd := by
  simp [AF.Carries,pair2,bip.iso]

theorem relation : a.boost.relation R i j =
    (tRight _).subVia (a.pair2 i j) (R i j) := by
  rw [AF.subVia, AF.sub, ← Mor.range_seq]
  unfold Room.Boost.relation
  apply congrArg Mor.range
  apply bip.ext_in
  · erw [bip.lift_fst,Mor.seq_assoc, ← (a.first i j).comm,
      ← Mor.seq_assoc, ← AF.map_seq]
    rfl
  · erw [bip.lift_snd,Mor.seq_assoc, ← (a.second i j).comm,
      ← Mor.seq_assoc, ← AF.map_seq]
    rfl

theorem sub (S : A.Cuts) : a.boost.sub S i j =
    (tRight _).subVia (a.pair i j).symm (S i j) := (Mor.range_seq ..)

omit [Abel C] in
theorem carries (x : Plug X W X') (p : X.Arr A) :
    (tRight _).Carries (x.pair i j).symm (a.pair i j).symm
      (p i j) (x.patch a p i j) := by
  let f := (tRight (W.pair i j)).map (p i j)
  change f ≫ₐ (a.pair i j).inv =
    (x.pair i j).inv ≫ₐ (x.pair i j).hom ≫ₐ f ≫ₐ (a.pair i j).inv
  simp

variable [Measured C] [TensorMeasured C]

theorem first_sub :
    bip.fst.push (a.boost.relation R i j) =
      a.boost.sub (fun i j => bip.fst.push (R i j)) i j := by
  erw [relation,sub]
  exact ((a.first i j).subVia_push (tRight_exact _) _).symm

theorem report (u : Cue X Y A) (x : Plug X W X') (y : Plug Y W Y') :
    a.boost.relation u.report i j = (u.patch x y a).report i j := by
  let F := tRight (W.pair i j)
  have lift : F.Carries (x.pair i j).symm (a.pair2 i j)
      (bip.lift (u.p i j) (u.q i j)) (bip.lift (x.patch a u.p i j) (x.patch a u.q i j)) := by
    unfold AF.Carries F
    apply bip.ext_in
    · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_fst, ← (a.first i j).comm,
        ← Mor.seq_assoc, ← AF.map_seq,bip.lift_fst]
      exact (a.carries i j x u.p).comm
    · rw [Mor.seq_assoc,Mor.seq_assoc,bip.lift_snd, ← (a.second i j).comm,
        ← Mor.seq_assoc, ← AF.map_seq,bip.lift_snd]
      exact (a.carries i j x u.q).comm
  rw [relation]
  unfold Cue.report
  erw [lift.subVia_push (tRight_exact _),
    (y.carries i j x u.g).subVia_ker (tRight_exact _)]
  rfl

theorem loss {η : ℝ} (S : A.Relations)
    (h : (len C).sbDist (R i j) (S i j) ≤ η * len C (A.pair i j)) :
    (len C).sbDist (a.boost.relation R i j) (a.boost.relation S i j)
      ≤ η * len C (A'.pair i j) := by
  rw [relation,relation]
  refine ((len C).sbDist_push ..).trans ?_
  rw [(tRight_scales _).sbDist_mul,(len C).iso (a.pair i j),len_tObj (A.pair i j) (W.pair i j)]
  refine (mul_le_mul_of_nonneg_left h ((len C).nonneg (W.pair i j))).trans_eq ?_
  ring

end Plug

end OAI.NumberTheory.Langlands.Recording.Console
