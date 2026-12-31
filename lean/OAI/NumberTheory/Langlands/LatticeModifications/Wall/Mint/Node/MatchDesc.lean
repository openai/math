module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import OAI.NumberTheory.Langlands.AG.Stack
import OAI.NumberTheory.Langlands.AG.StampDesc
import OAI.NumberTheory.Langlands.AG.EPicR.FpqcR
import OAI.NumberTheory.Langlands.AG.WK.KoszEqual

/-! # Descent of matching -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {Y : Node k} {U : Space k} {f : U ⟶ Y.space}

lemma kPull_restrict [WK.StackAPI k] (hf : FpqcSurj f) :
    Function.Bijective (Y.fromRestrict f).kPull :=
  WK.StackAPI.restrict Y.gd hf rfl

variable {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd} {j : ℕ}

lemma Match.of_restrict [WK.StackAPI k] (hf : FpqcSurj f) {x A}
    (h : Match (Y.restrict f) ((EPicR.pull (Y.fromRestrict f).map).comp H)
      j ((Y.fromRestrict f).kPull x) A) :
    Y.Match H j x A := by
  let r := Y.fromRestrict f
  have ff : r.map.FF := GD.ff_restrict ..
  have meas {M : ELine Y.gd} {L : ELine (Y.restrict f).gd} {v}
      (i : (M.pull r.map).sheaf ≅ L.sheaf) (e : EPicR.cls L = EPicR.pull r.map (H v)) :
      EPicR.cls M = H v := by
    apply EPicR.inj_fpqc r.map ff hf
    rw [EPicR.pull_cls, ← e]
    exact congrArg RealCoeff.of (ELine.cls_eq i)

  suffices ∃ y, r.kPull y = r.kPull x ∧ Y.Match H j y A by
    obtain ⟨y,e,w⟩ := this
    exact ((kPull_restrict hf).injective e) ▸ w
  change Match _ _ _ (r.kPull x) _ at h
  generalize r.kPull x = z at *
  induction h with
  | line L g e =>
    obtain ⟨M,⟨i⟩⟩ := L.exists_desc r.map ff hf
    have w : Set.univ ⊆ Y.cap := by
      rintro y -
      obtain ⟨x,rfl⟩ := hf.pt y
      exact g (a:=x) trivial
    exact ⟨_, by rw [Map.kPull_line, WK.LE_iso _ _ i], .line M w (meas i e)⟩
  | slice L s g e p =>
    obtain ⟨M,⟨i⟩⟩ := L.exists_desc r.map ff hf
    obtain ⟨t,d⟩ := s.exists_desc r.map ff hf
    have w : t.supp ⊆ Y.cap := by
      intro y
      obtain ⟨x,rfl⟩ := hf.pt y
      have u := d.supp
      rw [EStamp.pull_supp] at u
      exact fun h => g (a:=x) (by rw [← u]; exact h)
    exact ⟨_, by rw [Map.kPull_slice, WK.LE_iso _ _ i, WK.koszE_same d _ g],
      .slice M t w (meas i e) (meas d.choose p)⟩
  | zero => exact ⟨_,map_zero _,.zero⟩
  | add _ _ a b =>
    obtain ⟨y,rfl,w⟩ := a
    obtain ⟨t,rfl,g⟩ := b
    exact ⟨_,map_add ..,w.add g⟩
  | smul _ q a =>
    obtain ⟨y,rfl,w⟩ := a
    exact ⟨_,map_smul ..,w.smul q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
