module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitChip

import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Cashing a coupon on a layout

The array entries are explicitly generic. They can be brought back to
the physical weave by a gate. Optional external factor.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Rates Lab
open scoped Ac

variable {G I : Type*} [Fintype G] [Fintype I] {q : Coupon G}
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {H : ℝ}

section

variable {A B Z : FB C} {X : C}

omit [GenericKit.{0}] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] in
private lemma through_iso {Y Z : C} {ι : Type*} [Fintype ι] (f : IsoA Y Z)
    {x : ι → Sb Y} {y : ι → Sb Z} (h : ∀ i, y i = f.hom.push (x i)) (d : ℝ) :
    through (Finset.univ.sup y) d = through (Finset.univ.sup x) d := by
  rw [funext h, ← push_fin_sup, through_monic f.hom_monic]

omit [GenericKit.{0}] [LengthComplete C] in
private lemma through_assoc {Y Z : C} {ι : Type*} [Fintype ι]
    (x : ι → Sb X) (y : ι → Sb Y) (z : ι → Sb Z) (d : ℝ) :
    through (Finset.univ.sup fun i => (x i).tensor ((y i).tensor (z i))) d =
      through (Finset.univ.sup fun i => ((x i).tensor (y i)).tensor (z i)) d :=
  through_iso (tAssoc ..) (fun _ => (Sb.assoc_push_tensor ..).symm) d

end

variable {K : LabelKit} (R : KitRep K (FB C))
  {W S L : Lab K}
  (w : G × I → Sb (gen C (R.wire W))) (s : G × I → Sb (gen C (R.wire S)))
  (c : G × I → Sb (gen C (R.wire L))) (g : Gate (W.prod S) L)
  (hc : ∀ i, c i = R.fiber.sub.act g (R.fiber.sub.mul (w i) (s i)))

include hc

omit [Fintype G] [Fintype I] in
private lemma split_eq (i) :
    genRed H (c i) =
      ((win H).iso ((R.tensIso _ _).trans (R.gate g))).hom.push
      ((genRed H (w i)).tensor (genRed H (s i))) := by
  rw [hc, R.fiber.sub_act, R.fiber.sub_mul, R.fiber_gate, R.fiber_tensIso]
  change genRed H (((gen C).map (R.gate g).hom).push
      (((gen C).map (R.tensIso _ _).hom).push _)) =
    ((win H).map (_ ≫ₐ _)).push _
  rw [genRed_push (R.gate g).hom_isIso.strictMono, genRed_push
    (R.tensIso _ _).hom_isIso.strictMono, genRed_tensor, AF.map_seq, Mor.seq_push]

variable {p k err m slip toll δ h : ℝ}
  (tr : q.Trial (fun i => genRed H (s i)) p k err)
  (bal : q.Balanced I k err slip toll δ)
  (hd : h ≤ H) (reach : ∀ g, H - h ≤ q.down g)
include tr bal hd reach

lemma cash (wage : q.Stakes H (fun i => genRed H (w i)) m slip toll) :
    ((1-δ) * (Fintype.card G * k * p * m)) * (H-h) ≤
      gap (Finset.univ.sup fun i => genTail H H (c i))
          (Finset.univ.sup fun i => genTail H h (c i)) := by
  simp only [genTail_self]
  have e₀ i : genTail H h (c i) = spend (H-h) (genRed H (c i)) := rfl
  simp only [e₀, ← spend_sup]
  rw [← through]
  rw [through_iso _ (split_eq R w s c g hc)]
  exact Coupon.redeem tr wage bal (sub_nonneg.mpr hd) reach

lemma cash_extra {X : C} (x : G × I → Sb X)
    (wage : q.Stakes H (fun i => (x i).tensor (genRed H (w i))) m slip toll) :
    ((1-δ) * (Fintype.card G * k * p * m)) * (H-h) ≤
      gap (Finset.univ.sup fun i => (x i).tensor (genTail H H (c i)))
          (Finset.univ.sup fun i => (x i).tensor (genTail H h (c i))) := by
  simp only [genTail_self]
  have e₀ i : genTail H h (c i) = spend (H-h) (genRed H (c i)) := rfl
  simp only [e₀, tensor_spend_right, ← spend_sup]
  rw [← through]
  let f := (win H).iso ((R.tensIso _ _).trans (R.gate g))
  have e i : (x i).tensor (genRed H (c i)) =
      ((IsoA.refl X).tensor f).hom.push
      ((x i).tensor ((genRed H (w i)).tensor (genRed H (s i)))) := by
    change _ = (aid X ⊗ₐ f.hom).push _
    rw [Sb.push_tensor, Mor.aid_push, split_eq R w s c g hc]
  rw [through_iso _ e, through_assoc]
  exact Coupon.redeem tr wage bal (sub_nonneg.mpr hd) reach

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
