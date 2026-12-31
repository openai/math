module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Sending horizontal cuts to a scope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S : Scope C} {R : Arith} {P : S.Paint R}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ} {X Y : C}
variable (K : Card P t p m)

def stamp (a : Sb (K.up X)) : S.Cut X :=
  K.send (Function.invFun (inc K.s.H).sub a)

theorem signed (a : Sb (K.s.wire X)) :
    K.stamp ((inc K.s.H).sub a) = K.send a := by
  unfold stamp
  rw [Function.leftInverse_invFun
    ((inc_faithful K.s.H).sub_injective) a]

theorem signed_range {B} (f : Mor B (K.s.wire X)) :
    K.stamp ((inc K.s.H).map f).range = K.send f.range := by
  rw [← (inc_exact _).sub_range, K.signed]

theorem find (a : Sb (K.up X)) :
    ∃ B, ∃ f : Mor B (K.s.wire X), ((inc K.s.H).map f).range = a := by
  have := K.complete
  obtain ⟨b, rfl⟩ := inc_sub_surj a
  exact ⟨_, b.incl, rfl⟩

theorem stamp_weight (a : Sb (K.up X)) :
    (length K.s.H).sb a = ENNReal.ofReal (rk (K.stamp a)) := by
  have := K.complete
  obtain ⟨b, rfl⟩ := inc_sub_surj a
  rw [K.signed, K.send.rk_app]
  change (length K.s.H).rk ((inc K.s.H).map b.incl) = _
  rw [Length.rk_monic _ ((inc_exact _).map_monic b.incl_monic), length_inc]
  rfl

theorem stamp_inf (a b : Sb (K.up X)) : K.stamp (a ⊓ b) = K.stamp a ⊓ K.stamp b := by
  have := K.complete
  obtain ⟨a, rfl⟩ := inc_sub_surj a
  obtain ⟨b, rfl⟩ := inc_sub_surj b
  rw [← (inc_exact _).sub_inf, K.signed, K.signed, K.signed, K.send.app_inf]

theorem stamp_map (f : Mor X Y) (a : Sb (K.up X)) :
    K.stamp ((K.up.map f).push a) = S.sys.map f (K.stamp a) := by
  have := K.complete
  obtain ⟨a, rfl⟩ := inc_sub_surj a
  change K.stamp (((inc K.s.H).map _).push _) = _
  rw [← (inc_exact _).sub_push, K.signed, K.signed]
  exact K.send.app_map f _

theorem stamp_pre (f : Mor X Y) (a : Sb (K.up Y)) :
    K.stamp ((K.up.map f).pull a) = S.sys.pre f (K.stamp a) := by
  have := K.complete
  obtain ⟨a, rfl⟩ := inc_sub_surj a
  change K.stamp (((inc K.s.H).map _).pull _) = _
  rw [← (inc_exact _).sub_pull, K.signed, K.signed]
  exact K.send.app_pre f _

private theorem range_comap {A B X : Prolongation K.s.H}
    (f : Mor A X) (i : IsoA A B) (g : Mor B X) (h : f = i.hom ≫ₐ g) : f.range = g.range := by
  rw [h, Mor.range_seq, i.hom_epic.range, Mor.push_top]

theorem stamp_cyl (Y : C) (a : Sb (K.up X)) :
    K.stamp ((K.up.mul X Y).hom.push ((tRight (K.up Y)).sub a)) =
    S.sys.ten.cyl Y (K.stamp a) := by
  obtain ⟨B, f, rfl⟩ := K.find a
  rw [K.signed_range, ← K.send.app_cyl, K.s.wire.wireSys_cyl,
    (tRight_exact _).sub_range, (tRight_exact _).sub_range,
    ← Mor.range_seq, ← Mor.range_seq, ← K.signed_range]
  congr 1
  refine range_comap K _ ((incT K.s.H).mul B (K.s.wire Y)) _ ?_
  change _ ≫ₐ ((incT K.s.H).mul _ _).hom ≫ₐ _ = _ ≫ₐ (incT K.s.H).map (_ ≫ₐ _)
  dsimp only [tRight]
  erw [AF.map_seq, ← Mor.seq_assoc, (incT _).mul_nat_right f (K.s.wire Y), Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
