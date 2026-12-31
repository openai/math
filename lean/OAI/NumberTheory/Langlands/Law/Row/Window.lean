module

public import OAI.NumberTheory.Langlands.Law.Row
public import OAI.NumberTheory.Langlands.TransverseAction

/-!
# Producing certificates from transverse projections

The overlap estimate in our orientation, and normalization to
length-one batteries.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Row

open CategoryTheory.Langlands
open scoped Ac
open Transverse ActionA

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable {X Y a W : A} (D : Sb (X ⊗ₒ a))

def rot : Sb (a ⊗ₒ X) := (tBraid X a).hom.push D

omit [Abel A] [Measured A] [TensorMeasured A] in
private theorem swap (T : A) :
    ((regular A).swap a X T).hom = (tSwapRight a X T).hom := by
  apply (tAssoc a T X).hom_isIso.cancel_right.mp
  rw [tSwapRight_assoc]
  exact (regular A).swap_assoc a X T

private theorem overlap (T : A) (I : Sb (a ⊗ₒ T)) :
    (regular A).overlap I (rot D) =
      (tBraid X (a ⊗ₒ T)).hom.push (seat (inflate D T) I) := by
  have e :
      (tBraid X (a ⊗ₒ T)).hom.push ((tLeft X).sub I) = (tRight X).sub I := by
    change (tBraid ..).hom.push (X ◁ₐ I.incl).range = (I.incl ▷ₐ X).range
    rw [← Mor.range_seq,tBraid_nat,(tBraid ..).hom_epic.range_seq]
  rw [seat,(tBraid ..).hom_monic.push_inf,e,inf_comm,ActionA.overlap,swap]

  refine congrArg ((tRight X).sub I ⊓ ·) ?_
  change (tSwapRight ..).hom.push ((tRight T).sub (rot D)) = _
  rw [rot,(tRight_exact T).sub_push,← Mor.seq_push,tSwapRight_hom]
  change ((_ ▷ₐ T) ≫ₐ _).push _ = _
  rw [← Mor.seq_assoc,← wr_seq,tSymmetry,tMap_aid,Mor.aid_seq,Mor.seq_push]
  rfl

variable {f : Mor (X ⊗ₒ W) Y}

private theorem miss_rot (f : Mor (X ⊗ₒ W) Y) :
    miss f (boost D W) =
      (len A).sb ((tRight W).sub (rot D) ⊓ ((tAssoc a X W).hom ≫ₐ a ◁ₐ f).ker) := by
  let J := (tRight W).sub (rot D)
  have e : boost D W =
      ((tAssoc a X W).hom ≫ₐ (tBraid a (X ⊗ₒ W)).hom).push J := by
    change (tSwapRight _ _ _).hom.push _ = Mor.push _ ((tRight W).sub (rot D))
    rw [rot,(tRight_exact W).sub_push,← Mor.seq_push]
    rfl
  rw [miss,e]
  have m := (tAssoc a X W).hom_monic.seq (tBraid a (X ⊗ₒ W)).hom_monic
  rw [← Mor.push_inf_pull,(len A).sb_push_monic m,← Mor.ker_seq,
    Mor.seq_assoc,← tBraid_nat,← Mor.seq_assoc,(tBraid ..).hom_monic.ker_seq]

variable {y ε η : ℝ}

theorem miss_est (hf : Projects (len A) f y ε) (w : len A W = 1)
    (p : ∀ T I, ap (inflate D T) I ≤ y * (len A).sb I + η * len A T) :
    miss f (boost D W) ≤ η + len A a * ε := by
  have g : (regular A).Balanced (rot D) y η := by
    intro T I
    rw [overlap,Length.sb_push_monic _ (tBraid ..).hom_monic,mul_comm _ y]
    exact p T I
  have h := hf.action (regular_coherent A) (regular_isMeasured A) g
  rw [w,mul_one] at h
  rw [miss_rot]
  exact h

omit [Measured A] [TensorMeasured A] in
theorem inflate_range (T : A) :
    inflate D T = ((D.incl ▷ₐ T) ≫ₐ (tAssoc X a T).hom).range :=
  (Mor.range_seq ..).symm

theorem ap_twice (T : A) (I : Sb (a ⊗ₒ T)) (S : A) :
    ap (inflate D (T ⊗ₒ S)) (inflate I S) = len A S * ap (inflate D T) I := by
  let e := (tAssoc X (a ⊗ₒ T) S).trans ((tLeft X).iso (tAssoc a T S))
  have sub {Z} (g : Mor Z (X ⊗ₒ (a ⊗ₒ T))) :
      (tRight S).subVia e g.range =
        ((g ▷ₐ S) ≫ₐ (tAssoc X _ S).hom ≫ₐ (X ◁ₐ (tAssoc a T S).hom)).range := by
    change e.hom.push ((tRight S).sub g.range) = _
    rw [(tRight_exact S).sub_range,← Mor.range_seq]
    rfl
  have d : (tRight S).subVia e (inflate D T) = inflate D (T ⊗ₒ S) := by
    rw [inflate_range,sub,wr_seq,Mor.seq_assoc,tPentagon,← Mor.seq_assoc,tAssoc_nat,
      tMap_aid,Mor.seq_assoc,(tAssoc ..).hom_epic.range_seq,inflate_range]
  have i : (tRight S).subVia e ((tLeft X).sub I) = (tLeft X).sub (inflate I S) := by
    change (tRight S).subVia e (X ◁ₐ I.incl).range = _
    rw [sub,← Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc,← wl_seq,
      (tAssoc ..).hom_epic.range_seq,inflate_range,(tLeft_exact X).sub_range]
    rfl
  rw [ap,ap,seat,seat,← d,← i,← (tRight_exact S).subVia_inf,(tRight_scales S).len_subVia]

theorem almost_certified [AllLengths A] (hf : Projects (len A) f y ε) (w : len A W = 1)
    {δ : ℝ} (d : 0 < δ) :
    ∃ T I, len A T = 1 ∧
      miss f (boost D W) ≤ ap (inflate D T) I - y * (len A).sb I + (len A a * ε + δ) := by
  let η := miss f (boost D W) - (len A a * ε + δ)
  obtain ⟨T,I,p⟩ : ∃ T I, y * (len A).sb I + η * len A T < ap (inflate D T) I := by
    by_contra! k
    have m := miss_est D hf w k
    unfold η at m
    linarith only [m,d]
  have t : 0 < len A T := by
    apply ((len A).nonneg _).lt_of_ne
    intro z
    have i : (len A).sb I = 0 :=
      le_antisymm (((len A).sb_le I).trans (by rw [len_tObj,← z,mul_zero])) ((len A).nonneg _)
    have u := ap_le (inflate D T) I
    rw [i,mul_zero] at u
    rw [i,mul_zero,← z,mul_zero,add_zero] at p
    exact p.not_ge u
  obtain ⟨S,s⟩ := AllLengths.exists_len (C := A) _ (inv_pos.mpr t).le
  refine ⟨_,inflate I S,by rw [len_tObj,s,mul_inv_cancel₀ t.ne'],?_⟩
  rw [ap_twice,inflate,(tRight_scales S).len_subVia,s]
  rw [← sub_le_iff_le_add]
  rw [mul_left_comm y,← mul_sub]
  rw [le_inv_mul_iff₀ t,mul_comm]
  exact le_sub_iff_add_le'.mpr p.le

end OAI.NumberTheory.Langlands.Law.Row
