module

public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.WireSys.FlagOps

/-! Stable operations for a flag relation given by two embeddings. -/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open Langlands

open scoped Langlands.Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} [S.Complete] [T.Complete]
variable {e f : S.Emb T} {X Y : C}

@[expose]
def Paired (e f : S.Emb T) (x y : T.Flag X) : Prop :=
  ∃ a, e.flag a = x ∧ f.flag a = y

lemma Paired.zero : Paired e f (X := X) 0 0 :=
  ⟨0, e.spec.flag_zero, f.spec.flag_zero⟩

variable {x y x' y' : T.Flag X} (h : Paired e f x y)
include h

lemma Paired.trans (c : IsoA X Y) : Paired e f (T.trans c x) (T.trans c y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨_, e.flag_trans .., f.flag_trans ..⟩

lemma Paired.dilate (t : ℝ) : Paired e f (dilate t x) (dilate t y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨_, e.isometry_flag.dilate e.spec.flag_zero .., f.isometry_flag.dilate f.spec.flag_zero ..⟩

lemma Paired.interp (h' : Paired e f x' y') (t : ℝ) :
    Paired e f (interp x x' t) (interp y y' t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨_, e.isometry_flag.interp .., f.isometry_flag.interp ..⟩

lemma Paired.dist_eq (h' : Paired e f x' y') : dist x x' = dist y y' := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  rw [e.isometry_flag.dist_eq, f.isometry_flag.dist_eq]

variable [T.Independent]

lemma Paired.tensor [S.Independent] {v w : T.Flag Y} (h' : Paired e f v w) :
    Paired e f (T.tensor x v) (T.tensor y w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨_, e.flag_tensor .., f.flag_tensor ..⟩

omit h in
lemma dist_trans_tensor (hm : T.mass Y = 1) {Z : C} (c : IsoA (X ⊗ₒ Y) Z) (z : T.Flag Y) :
    dist (T.trans c (T.tensor x z)) (T.trans c (T.tensor y z)) = dist x y := by
  change rk (⊤ : T.pred Y) = 1 at hm
  rw [(T.isometry_trans c).dist_eq, tensor, IndepPair.dist_tensor2_left, hm, Real.sqrt_one, one_mul]

end OAI.NumberTheory.Langlands.WireSys
