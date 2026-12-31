module

public import OAI.NumberTheory.Langlands.ThreadOps
public import Mathlib.Data.Matrix.Block
import OAI.NumberTheory.Langlands.AcBasic

/-! # Calculating raw wire matrices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Matrix Kronecker Classical Mor
open scoped Ac

variable (K : Type) [Field K] {X Y Z W : Wires}

lemma over_track {f : Mor X Y} {t} (h : f.Tracks t) :
    ∀ᶠ i : Index in omega.f, f.wireOver K i.n = wire K (t i.n) := by
  filter_upwards [tendsto_n.eventually h.writes.wireMat_eq] with i hi
  rw [Mor.wireOver,hi,map_wire]

lemma over_zero (X Y : Wires) : ∀ᶠ i : Index in omega.f, (0 : Mor X Y).wireOver K i.n = 0 := by
  filter_upwards [tendsto_n.eventually (Writes.zero (X := X) (Y := Y)).wireMat_eq] with i hi
  ext; simp [wireOver,hi]

lemma over_aid (X : Wires) [∀ n, DecidableEq (X.Raw n)] :
    ∀ᶠ i : Index in omega.f, (aid X).wireOver K i.n = 1 := by
  simpa only [wire_id] using over_track K (Tracks.aid X)

set_option backward.isDefEq.respectTransparency.types false in
lemma over_seq (f : Mor X Y) (g : Mor Y Z) :
    ∀ᶠ i : Index in omega.f, (f ≫ₐ g).wireOver K i.n = g.wireOver K i.n * f.wireOver K i.n := by
  filter_upwards [tendsto_n.eventually ((Writes.rep f).seq (.rep g)).wireMat_eq] with i hi
  unfold wireOver
  rw [hi,Matrix.map_mul]

lemma over_add (f g : Mor X Y) :
    ∀ᶠ i : Index in omega.f, (f + g).wireOver K i.n = f.wireOver K i.n + g.wireOver K i.n := by
  filter_upwards [tendsto_n.eventually ((Writes.rep f).add (.rep g)).wireMat_eq] with i hi
  ext; simp [wireOver,hi]

set_option backward.isDefEq.respectTransparency.types false in
lemma over_inverse (e : IsoA X Y) [∀ n, DecidableEq (X.Raw n)] :
    ∀ᶠ i : Index in omega.f, e.inv.wireOver K i.n * e.hom.wireOver K i.n = 1 := by
  filter_upwards [over_seq K e.hom e.inv, over_aid K X] with i hi ho
  rw [←hi,e.hom_inv,ho]

lemma over_tensor (f : Mor X Y) (g : Mor Z W) :
    ∀ᶠ i : Index in omega.f, (f ⊗ₐ g).wireOver K i.n = f.wireOver K i.n ⊗ₖ g.wireOver K i.n := by
  filter_upwards [tendsto_n.eventually ((Writes.rep f).tensor (.rep g)).wireMat_eq] with i hi
  ext
  rw [wireOver, hi]
  exact map_mul (Int.castRingHom K) _ _

lemma over_inl (X Y : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.inl : Mor X (bip X Y)).wireOver K i.n =
      wire K (Sum.inl : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [tendsto_n.eventually (Writes.inl X Y).wireMat_eq] with i hi
  rw [wireOver,hi]
  exact map_wire (Int.castRingHom K) _

lemma over_fst (X Y : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.fst : Mor (bip X Y) X).wireOver K i.n =
      (wire K (Sum.inl : _ → X.Raw i.n ⊕ Y.Raw i.n))ᵀ := by
  filter_upwards [tendsto_n.eventually (Writes.fst X Y).wireMat_eq] with i hi
  rw [wireOver,hi]
  exact congrArg transpose (map_wire (Int.castRingHom K) _)

lemma over_inr (X Y : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.inr : Mor Y (bip X Y)).wireOver K i.n =
      wire K (Sum.inr : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [tendsto_n.eventually (Writes.inr X Y).wireMat_eq] with i hi
  rw [wireOver,hi]
  exact map_wire (Int.castRingHom K) _

lemma over_snd (X Y : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.snd : Mor (bip X Y) Y).wireOver K i.n =
      (wire K (Sum.inr : _ → X.Raw i.n ⊕ Y.Raw i.n))ᵀ := by
  filter_upwards [tendsto_n.eventually (Writes.snd X Y).wireMat_eq] with i hi
  rw [wireOver,hi]
  exact congrArg transpose (map_wire (Int.castRingHom K) _)

set_option backward.isDefEq.respectTransparency.types false in
lemma over_inl_fst (f : Mor (bip X Y) (bip Z W)) :
    ∀ᶠ i : Index in omega.f, (bip.inl ≫ₐ f ≫ₐ bip.fst).wireOver K i.n =
      (f.wireOver K i.n).submatrix (Sum.inl : _ → Z.Raw i.n ⊕ W.Raw i.n)
         (Sum.inl : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [over_seq K bip.inl (f ≫ₐ bip.fst), over_seq K f bip.fst,
    over_inl K X Y, over_fst K Z W] with i a b c d
  rw [a,b,c,d]
  ext
  rw [mul_wire_apply,wire_T_mul_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma over_inl_snd (f : Mor (bip X Y) (bip Z W)) :
    ∀ᶠ i : Index in omega.f, (bip.inl ≫ₐ f ≫ₐ bip.snd).wireOver K i.n =
      (f.wireOver K i.n).submatrix (Sum.inr : _ → Z.Raw i.n ⊕ W.Raw i.n)
         (Sum.inl : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [over_seq K bip.inl (f ≫ₐ bip.snd), over_seq K f bip.snd,
    over_inl K X Y, over_snd K Z W] with i a b c d
  rw [a,b,c,d]
  ext
  rw [mul_wire_apply,wire_T_mul_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma over_inr_fst (f : Mor (bip X Y) (bip Z W)) :
    ∀ᶠ i : Index in omega.f, (bip.inr ≫ₐ f ≫ₐ bip.fst).wireOver K i.n =
      (f.wireOver K i.n).submatrix (Sum.inl : _ → Z.Raw i.n ⊕ W.Raw i.n)
         (Sum.inr : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [over_seq K bip.inr (f ≫ₐ bip.fst), over_seq K f bip.fst,
    over_inr K X Y, over_fst K Z W] with i a b c d
  rw [a,b,c,d]
  ext
  rw [mul_wire_apply,wire_T_mul_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma over_inr_snd (f : Mor (bip X Y) (bip Z W)) :
    ∀ᶠ i : Index in omega.f, (bip.inr ≫ₐ f ≫ₐ bip.snd).wireOver K i.n =
      (f.wireOver K i.n).submatrix (Sum.inr : _ → Z.Raw i.n ⊕ W.Raw i.n)
         (Sum.inr : _ → X.Raw i.n ⊕ Y.Raw i.n) := by
  filter_upwards [over_seq K bip.inr (f ≫ₐ bip.snd), over_seq K f bip.snd,
    over_inr K X Y, over_snd K Z W] with i a b c d
  rw [a,b,c,d]
  ext
  rw [mul_wire_apply,wire_T_mul_apply]
  rfl

lemma over_map (f : Mor X Z) (g : Mor Y W) :
    ∀ᶠ i : Index in omega.f, (bip.map f g).wireOver K i.n =
      Matrix.fromBlocks (f.wireOver K i.n) 0 0 (g.wireOver K i.n) := by
  filter_upwards [over_inl_fst K (bip.map f g), over_inl_snd K (bip.map f g),
    over_inr_fst K (bip.map f g), over_inr_snd K (bip.map f g),
    over_zero K X W, over_zero K Y Z] with i a b c d u v
  simp [u,v] at a b c d
  ext (i|i) (j|j)
  · exact congrArg (fun M => M i j) a.symm
  · exact congrArg (fun M => M i j) c.symm
  · exact congrArg (fun M => M i j) b.symm
  · exact congrArg (fun M => M i j) d.symm

def splitCol (I : Type) : Matrix (I ⊕ I) I K := wire K Sum.inl + wire K Sum.inr

lemma over_diag (X : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.inl + bip.inr : Mor X (bip X X)).wireOver K i.n =
      splitCol K (X.Raw i.n) := by
  filter_upwards [over_add K (bip.inl (X := X)) bip.inr, over_inl K X X, over_inr K X X]
    with i a h k
  rw [a,h,k]; rfl

lemma over_codiag (X : Wires) :
    ∀ᶠ i : Index in omega.f, (bip.fst + bip.snd : Mor (bip X X) X).wireOver K i.n =
      (splitCol K (X.Raw i.n))ᵀ := by
  filter_upwards [over_add K (bip.fst (X := X)) bip.snd, over_fst K X X, over_snd K X X]
    with i a h k
  rw [a,h,k]; rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
