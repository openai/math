module

public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort
import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff
import OAI.NumberTheory.ShaFiniteness.Op.Division

/-!
# Padding trivial paths
-/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Op

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
  {W : Workshop D s} {M : Type} {l : Layout u M}
  {J : ArchKit D.arena} {S : Switch D.arena M} {X : D.script.R}

lemma OnPort.tri (h : OnPort W.pool X) : Tri W X := by
  obtain ⟨_,rfl⟩ := h
  intro x y g k
  exact (congrArg _ (diag_inflate W.orth.symm k)).le

lemma Tri.one : Tri W 1 := OnPort.one.tri

private lemma diag {x y : D.S} {g} (h : (1 : D.script.R).coeff x y g ≠ 0) : x = y := by
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

lemma Total.one : Total W 1 := by
  intro x y g k
  rw [diag k]

lemma Overflow.zero : Overflow W 0 := by
  intro x y g k
  exact (k (coeff_zero ..)).elim

lemma Step.refl : Step W J l S X X := by
  right
  exact ⟨1,.one,pure_one,rat_one,.one,.one,by simpa using Overflow.zero⟩

lemma Close.refl (h : Eligible D.n l.safe X) (t : Tri W X) :
    Close W J l S X X :=
  ⟨h, fun _ => X, rfl,rfl, fun _ => ⟨h,t⟩, fun _ _ => .refl⟩


lemma Translate.one {v : FinEmb D.K D.arena.p} : Translate W v 1 := by
  have k := (show (1 : D.script.R).Good D.n from good_one).local v
  refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩, by simp, ⟨k,by simpa using k⟩,
    1,k,pure_one, by simp, ?_⟩
  intro x y g e
  rw [diag e]
  standardize
  exact Nat.le_add_right ..

end OAI.NumberTheory.ShaFiniteness.Jets
