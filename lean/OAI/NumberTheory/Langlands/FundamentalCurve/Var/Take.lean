module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Change
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pollen

/-!
# Removing the core after adding pins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine

variable {N : Ac.{0}} {P : Palette N}
variable (m : Machine P) (c : Loom P m.A)

/-- Select extra pins. -/
abbrev surplus : c.pos → (m.take c).rows := Sum.inr ∘ Sum.inr

/-- Select core rows. -/
abbrev kept : m.rows → (m.take c).rows := Sum.map id Sum.inl

lemma bijective_take :
    Function.Bijective (Sum.elim (m.surplus c) (m.kept c)) := by
  let e := (Equiv.sumComm c.pos m.rows).trans (Equiv.sumAssoc m.A.pos m.pins.pos c.pos)
  suffices Sum.elim (m.surplus c) (m.kept c) = e by rw [this]; exact e.bijective
  funext i
  rcases i with (_|(_|_)) <;> rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

open Matrix
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable {A B : Shape}
variable (L : Meter M P)

section
variable (m : Machine P) (c : Loom P m.A)
local notation "u" => m.surplus c
local notation "v" => m.kept c
local notation "D" => L.sheet (m.take c)

lemma sheet_kept : (D).submatrix v v = L.sheet m :=
  L.sheet_hop (.take ..)

lemma flags_kept : L.flags (m.take c) ∘ v = L.flags m :=
  L.flags_hop (.take ..)

lemma sheet_surplus : (D).submatrix u u = L.diag c := by
  rw [sheet_eq, L.diag_take]
  rfl

lemma sheet_cross :
    (D).submatrix u v = fromCols (L.queries c)ᴴ 0 := by
  rw [sheet_eq, L.diag_take, L.queries_take]
  unfold ModeAlg.attach
  rw [conjTranspose_zero]
  exact Matrix.ext fun i j => by cases j <;> rfl

lemma cull_take :
    M.cull D u v =
      L.diag c - (L.queries c)ᴴ *
        (M.inv (L.sheet m)).submatrix Sum.inl Sum.inl * L.queries c := by
  classical
  have he : (D).submatrix u v =
      (L.queries c)ᴴ * (M.entry (@Sum.inl _ m.pins.pos))ᴴ := by
    rw [L.sheet_cross, M.entry_inl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      mul_fromCols, conjTranspose_one, conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero]
  rw [ModeAlg.cull, L.sheet_surplus, he, L.sheet_kept,
    ModeAlg.schur, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, M.submatrix_eq_mul]
  simp only [Matrix.mul_assoc]

end

abbrev back (X : M.Sq A.pos) (c : Loom P A) : M.Sq c.pos :=
  L.diag c - (L.queries c)ᴴ * X * L.queries c

section
variable {X : M.Sq A.pos}

lemma hermitian_back (h : X.IsHermitian) (c : Loom P A) :
    (L.back X c).IsHermitian := by
  rw [back]
  apply (L.hermitian_diag c).sub
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, h.eq, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma back_shiftL (f : A.pos ↪ B.pos) (c : Loom P A) (Y : M.Sq B.pos) :
    L.back Y (shiftL f c) = L.back (Y.submatrix f f) c := by
  rw [back, back, L.diag_shiftL, L.queries_shiftL, M.submatrix_eq_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma back_emb (X : M.Sq A.pos) {c d : Loom P A} (e : c.Emb d) :
    (L.back X d).submatrix e e = L.back X c := by
  change (L.diag d).submatrix e e -
    ((L.queries d)ᴴ * X * L.queries d).submatrix e e = _
  rw [L.diag_emb, back, ← L.queries_emb e, ← M.mul_entry,
    conjTranspose_mul, M.submatrix_eq_mul]
  simp only [Matrix.mul_assoc]

lemma back_pair (h : X.IsHermitian) (c d : Loom P A) :
    L.back X (c.pair d) =
      M.attach (L.back X c) (-((L.queries c)ᴴ * X * L.queries d)) (L.back X d) := by
  unfold back
  rw [L.diag_pair, L.queries_pair, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul]
  rw [fromRows_mul_fromCols, ← zero_sub ((L.queries c)ᴴ * X * L.queries d),
    M.attach_sub]
  unfold ModeAlg.attach
  simp only [conjTranspose_mul, h.eq, conjTranspose_conjTranspose, Matrix.mul_assoc]

open scoped ModeAlg.BlockNorm

lemma lipschitz_back (c : Loom P A) :
    ∃ C, LipschitzWith C (fun X => L.back X c) := by
  let f := (M.sandwich (L.queries c)ᴴ).toContinuousLinearMap
  have he : (fun X => L.back X c) = (fun X => L.diag c - f X) := by
    funext X
    change L.back X c = L.diag c - M.sandwich _ X
    rw [M.sandwich_apply, conjTranspose_conjTranspose]
  rw [he]
  exact ⟨_, (LipschitzWith.const _).sub f.lipschitzWith⟩

end

section

variable [Abel N] [Tensor N] [Measured N]
variable {L} {S : Scene P} (l : L.Sound S)
variable {m : Machine P} (hs : ∀ i, L.spread (m.pins.lab i).stamp = true)
  (hp : M.BasePD (L.queries m.pins))

include l hs in
lemma Sound.sheet_base :
    L.sheet m = M.baseMatrix (L.queries m.pins) := by
  rw [sheet_eq, l.diag_spread hs]
  rfl

omit [Abel N] [Tensor N] [Measured N] in
include hs in
lemma flags_all : ∀ i, L.flags m i = true
  | .inl _ => rfl
  | .inr i => hs i

include l hs hp

lemma Sound.cull_core (c : Loom P m.A) :
    M.cull (L.sheet (m.take c)) (m.surplus c) (m.kept c) =
      L.back (M.fullCov (L.queries m.pins)) c := by
  rw [L.cull_take, l.sheet_base hs, hp.inv_left]

variable [MatrixVolume.MixedTheorem]

lemma Sound.rk_core :
    rk (S.rel m) = L.bonuses m.pins * M.det (M.baseMatrix (L.queries m.pins)) := by
  rw [l.rank, l.sheet_base hs]
  exact congrArg _ (M.pollen_det l.laws hp.pd (flags_all hs))

lemma Sound.rk_core_pos : 0 < rk (S.rel m) := by
  rw [l.rk_core hs hp]
  exact mul_pos (l.bonuses_pos _) hp.pd.det_pos

lemma Sound.rk_take (c : Loom P m.A) :
    rk (S.rel (m.take c)) = rk (S.rel m) * L.bonuses c *
      M.pollen L.V (fun i => L.spread (c.lab i).stamp)
        (L.back (M.fullCov (L.queries m.pins)) c) := by
  rw [l.rank, bonuses_take, l.rk_core hs hp]
  have hp' : ∀ i, L.flags (m.take c) (m.kept c i) = true := by
    intro i
    exact (congrFun (L.flags_kept m c) i).trans (flags_all hs i)
  change _ * M.pollen _ _ _ = _
  rw [M.pollen_remove l.laws _ _ (hermitian_sheet ..) (m.bijective_take c) hp' ?_,
    sheet_kept, l.sheet_base hs, l.cull_core hs hp]
  · rw [← mul_assoc, mul_right_comm (L.bonuses m.pins)]
    rfl
  · rw [sheet_kept, l.sheet_base hs]
    exact hp.pd

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Scene
open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N]
variable {P : Palette N}

lemma rk_link_eq (S : Scene P) (m : Machine P) (c : Loom P m.A) :
    rk (S.link m c) = rk (S.rel (m.take c)) :=
  (len N).sb_push_monic (m.onTake c).inv_monic _

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Scene
