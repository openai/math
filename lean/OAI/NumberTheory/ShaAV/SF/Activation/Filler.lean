module

public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff
import OAI.NumberTheory.ShaFiniteness.Op.Division

/- Modified from ShaFiniteness.Activation.Filler; see also credits in ShaFiniteness. -/

/-!
# Padding trivial paths
-/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Op

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
  {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
  {J : ArchKitV D.arena} {S : SwitchV D.arena M} {X : D.script.R}

lemma OnPort.triV (h : OnPort W.pool X) : TriV W X := by
  obtain ⟨_,rfl⟩ := h
  intro x y g k
  exact (congrArg _ (diag_inflate W.orth.symm k)).le

lemma TriV.one : TriV W 1 := OnPort.one.triV

private lemma diagV {x y : D.S} {g} (h : (1 : D.script.R).coeff x y g ≠ 0) : x = y := by
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

lemma TotalV.one : TotalV W 1 := by
  intro x y g k
  rw [diagV k]

lemma OverflowV.zero : OverflowV W 0 := by
  intro x y g k
  exact (k (coeff_zero ..)).elim

lemma StepV.refl : StepV W J l S X X := by
  right
  exact ⟨1,.one,pure_one,rat_one,.one,.one,by simpa using OverflowV.zero⟩

lemma CloseV.refl (h : Eligible D.n l.safe X) (t : TriV W X) :
    CloseV W J l S X X :=
  ⟨h, fun _ => X, rfl,rfl, fun _ => ⟨h,t⟩, fun _ _ => .refl⟩

lemma TranslateV.one {v : FinEmb D.K D.arena.p} : TranslateV W v 1 := by
  have k := (show (1 : D.script.R).Good D.n from good_one).local v
  refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩, by simp, ⟨k,by simpa using k⟩,
    1,k,pure_one, by simp, ?_⟩
  intro x y g e
  rw [diagV e]
  standardize
  exact Nat.le_add_right ..

end OAI.NumberTheory.ShaFiniteness.Jets
