module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Mark
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Posting arrows from sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S : Scope C} {R : Arith} {P : S.Paint R}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ}
variable (K : Card P t p m)

/-- When sections are actual, we can use arrows between horizontal
wires; send these down the diagonal too. -/
theorem reader [R.Coherent] {F : AF R.C C} (i : AI (F.seq K.up.toAF) K.mid) :
    Nonempty (K.store.Reader (R.obj.seq F)) := by
  have := K.complete
  have ff := inc_faithful K.s.H
  have full := ff.full_of_sub_surjective (fun _ => inc_sub_surj)
  have r (A X) (a : Mor (K.mid A) (K.j m (wb P X))) :=
    full ((i.app A).hom ≫ₐ a ≫ₐ (K.meet X).inv)
  choose read hr using r
  let U : Scope C := { D := _, F := K.s.wire }
  let j : U.Shift S := ⟨K.send⟩
  refine ⟨⟨fun {A X} a => j.arr (read (R.obj A) X a), ?_, ?_, ?_, ?_⟩⟩
  · intro A B X f a
    erw [← j.arr_map, ← j.arr_seq]
    apply congrArg
    change read .. = K.s.wire.map _ ≫ₐ read ..
    apply ff
    erw [AF.map_seq, hr, hr, raₐ% i.natural (R.obj.map f), Mor.seq_assoc]
  · intro A X Y a f
    erw [← j.arr_map, ← j.arr_seq]
    apply congrArg
    change read .. = read .. ≫ₐ K.s.wire.map _
    apply ff
    erw [AF.map_seq, hr, hr, Mor.seq_assoc a, meet_inv_nat, Mor.seq_assoc (i.app _).hom, Mor.seq_assoc a]
    rfl
  · intro A X a
    rw [← Mor.push_top]
    change S.push _ ⊤ = K.stamp ((K.meet X).inv.push a.range)
    erw [← j.e.app_top, ← j.push]
    change K.send ((read ..).push ⊤) = _
    rw [Mor.push_top, ← K.signed_range, hr, Mor.range_seq,
      (i.app _).hom_epic.range, Mor.push_top, Mor.range_seq]
  · intro A
    rw [← K.send.mass_eq]
    change (Langlands.len K.s.H).sb ⊤ = R.capacity 0 (R.obj A)
    rw [Length.sb_top]
    apply (ENNReal.ofReal_eq_ofReal_iff (Length.nonneg _ _) (R.capacity_nonneg ..)).mp
    rw [← K.mid_length, ← Length.iso _ (i.app (R.obj A))]
    exact (length_inc _).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
