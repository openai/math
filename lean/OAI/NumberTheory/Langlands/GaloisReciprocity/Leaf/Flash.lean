module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Probe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber

/-! Local reading invariant under gates. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open ArithmeticIntersections OrderDual _root_.MeasureTheory Arith Tiles
open scoped Ac

variable {R : Arith} {v : R.Place}

section
variable (s : Specialization v) [s.Good] (e : v.Eval) (d : ℝ) (C : R.Bundle)

private theorem loss_push_le (i : IsoA C.obj C.obj) (x y : C.Cut) :
    e.overlap s d C ((C.map C i.hom).push x) ((C.map C i.hom).push y) ≤
      e.overlap s d C x y := by
  let U := s.sp (-d) 0 C x ⊔ s.sp (-d) 0 C y
  let j := (v.reduce (-d) 0).iso i
  have h (X : Sb (v.reduce (-d) 0 C.obj)) : v.IsLocal X.obj :=
    (v.isLocal_reduce ..).of_monic X.incl_monic
  unfold Place.Eval.overlap
  apply sub_le_sub_left
  rw [← e.len_range_aux (h U) (U.incl_monic.seq j.hom_monic)]
  apply e.mono_len_aux (h _) (Sb.ofLE_monic _)
  rw [Mor.range_seq, Sb.range_incl]
  dsimp only [U]
  rw [Mor.push_sup]
  exact sup_le_sup (s.push_sp_le _ _ C C i.hom le_rfl) (s.push_sp_le _ _ C C i.hom le_rfl)

theorem loss_push (i : IsoA C.obj C.obj) (x y : C.Cut) :
    e.overlap s d C ((C.map C i.hom).push x) ((C.map C i.hom).push y) =
      e.overlap s d C x y := by
  apply le_antisymm (loss_push_le ..)
  have h := loss_push_le s e d C i.symm ((C.map C i.hom).push x) ((C.map C i.hom).push y)
  simpa [← Mor.seq_push, ← Bundle.map_seq] using h

end

namespace Probe

variable {K : Sky} {S : Static} {k : Seat R K} {F : Surface K S}
  {X : Shape K} {d : ℝ} (P : Probe k F X v d)
  {A : Alphabet} (x y : (F.slot X).Cut A)


theorem rot [v.canSpec.Good] (g : Equiv.Perm A) (e : v.Eval) :
    P.sensor.ol ((F.slot X).push (pull g) x) ((F.slot X).push (pull g) y) e = P.sensor.ol x y e := by
  let f : A.Gate A := ⟨g.symm, trivial⟩
  let U := k.t.T P.w
  let V := P.pad A
  let i := P.a.r.iso f
  let j := (tLeft U.obj).iso i.bdlObj
  have he : (P.space A).map (P.space A) j.hom = U.gen ◁ₐ i.bdlGen.hom := by
    have h := Bundle.map_tensor U V U V (aid U.obj) i.bdlObj.hom
    rw [Bundle.map_aid] at h
    exact h
  have h (x : (F.slot X).Cut A) :
      (P.read ((F.slot X).push (pull g) x)).ofDual =
        ((P.space A).map (P.space A) j.hom).push (P.read x).ofDual := by
    rw [he, read, P.deck.read_push]
    exact P.a.r.weave_gate U f _
  simp only [sensor, h]
  exact loss_push ..

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
