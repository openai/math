module

public import OAI.NumberTheory.Langlands.LatticeModifications.Agrees
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size

/-!
# Size control from data and closing frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {x : C.MerTune Q} {r : ℝ}
  (hd : x.data.Pole r) (hc : ∀ i, (x.close i).Pole r)

namespace Shape

variable (S) in
def boost : ℝ := 3 + ∑ i, ((S.profile i).word.length : ℝ)

lemma boost_ge (S : Shape R) : 3 ≤ S.boost :=
  le_add_of_nonneg_right (by positivity)

lemma boost_len (S : Shape R) (i) : 3 + ((S.profile i).word.length : ℝ) ≤ S.boost :=
  add_le_add le_rfl (Finset.single_le_sum (f := fun i => ((S.profile i).word.length : ℝ))
    (fun i _ => by positivity) (Finset.mem_univ i))

namespace Matrices

lemma Pole.mono {B : Type} [NormedCommRing B] {v : S.Matrices B} {s}
    (h : v.Pole r) (le : r ≤ s) : v.Pole s :=
  ⟨fun i j => (h.before i j).mono le,fun i => (h.last i).mono le⟩

end Matrices
end Shape

namespace Scene.MerTune

include hd hc

private lemma pole_latFrame (i j) :
    ((x i).latFrame j).Pole ((2 + (S.profile i).word.length - j.val) * r) := by
  induction j using Fin.reverseInduction with
  | last =>
    have e := (x i).close_eq
    rw [← mul_inv_eq_iff_eq_mul] at e
    rw [← e]
    exact ((hc i).mul ((Gauge.pole_ofWB ..).mpr (hd.last i)).inv).mono
      (by rw [Fin.val_last]; exact le_of_eq (by ring))
  | cast j ih =>
    have e := (x i).latFrame_succ j
    rw [← mul_inv_eq_iff_eq_mul,← mul_inv_eq_iff_eq_mul] at e
    rw [← e]
    exact ((ih.mul (Step.pole_diag _ _).inv).mul
      ((Gauge.pole_ofWB ..).mpr (hd.before i _)).inv).mono
      (by simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring))

lemma size_boost (hr : 0 ≤ r) : x.Size (S.boost * r) := by
  have le : r ≤ S.boost * r := le_mul_of_one_le_left hr (by linarith [S.boost_ge])
  refine ⟨hr.trans le,hd.mono le,fun i => (hc i).mono le,?_⟩
  rintro ⟨i,j⟩
  unfold tail
  have hp : ((x i).prev j).Pole ((2 + (S.profile i).word.length) * r) := by
    cases j
    · exact (pole_latFrame hd hc i _).mono
        (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hr)
    · exact Gauge.Pole.one.mono (by positivity)
  refine (hp.mul ((Gauge.pole_ofWB ..).mpr (hd.before i j))).mono ?_
  nlinarith [S.boost_len i]

end Scene.MerTune
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
