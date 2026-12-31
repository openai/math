module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kernel
public import OAI.NumberTheory.Langlands.ActionA.Functor

/-!
# Kernel and cokernel of a module transformation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ActionA

variable {A C D : Ac.{0}} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A}

namespace Wk

private def long (F : Wk S T) (X : C) (a b : A) :=
  (T.right b).map (move F X a).hom ≫ₐ
    (move F _ _).hom ≫ₐ (af F).map (S.assoc X a b).hom

private def short (F : Wk S T) (X : C) (a b : A) :=
  (T.assoc (af F X) a b).hom ≫ₐ (move F X _).hom

private def one (F : Wk S T) (X : C) :=
  (move F X _).hom ≫ₐ (af F).map (S.unit X).hom

variable {F G : Wk S T} (t : Mor F G)

private theorem over' (X : C) (a : A) :
    (T.right a).map (app t X) ≫ₐ (move G X a).hom =
      (move F X a).hom ≫ₐ app t (S X a) := over t X a

private theorem long_nat (X : C) (a b : A) :
    long F X a b ≫ₐ app t _ =
      (T.right b).map ((T.right a).map (app t X)) ≫ₐ long G X a b := by
  simp only [long, Mor.seq_assoc, nat]
  rw [← Mor.seq_assoc (move F _ _).hom, ← over', Mor.seq_assoc,
    ← Mor.seq_assoc, ← AF.map_seq, ← over', AF.map_seq, Mor.seq_assoc]

private theorem short_nat (X : C) (a b : A) :
    short F X a b ≫ₐ app t _ =
      (T.right b).map ((T.right a).map (app t X)) ≫ₐ short G X a b := by
  have ha := T.assoc_nat (app t X) (aid a) (aid b)
  rw [tMap_aid] at ha
  rw [short, short, Mor.seq_assoc, ← over, ← Mor.seq_assoc, ← ha, Mor.seq_assoc]
  rfl

private theorem one_nat (X : C) :
    one F X ≫ₐ app t X = (T.right (tUnit A)).map (app t X) ≫ₐ one G X := by
  rw [one, one, Mor.seq_assoc, nat, ← Mor.seq_assoc, ← over', Mor.seq_assoc]

private theorem strong_iff :
    Strong F ↔ (∀ X a b, long F X a b = short F X a b) ∧
      (∀ X, one F X = (T.unit _).hom) :=
  ⟨fun h => ⟨h.assoc, h.unit⟩, fun h => ⟨h.left,h.right⟩⟩

variable [Abel D]

theorem strong_of_monic (m : ∀ X, (app t X).Monic) (h : Strong G) : Strong F := by
  obtain ⟨ha,hu⟩ := strong_iff.mp h
  refine strong_iff.mpr ⟨fun X a b => (m (S X (a ⊗ₒ b))).cancel.mp ?_,
    fun X => (m X).cancel.mp ?_⟩
  · rw [long_nat, short_nat, ha]
  · rw [one_nat, hu]
    exact T.unit_nat ..

theorem strong_of_epic (flat : Flat T) (m : ∀ X, (app t X).Epic) (h : Strong F) : Strong G := by
  obtain ⟨ha,hu⟩ := strong_iff.mp h
  refine strong_iff.mpr ⟨fun X a b =>
      ((flat b).map_epic ((flat a).map_epic (m X))).cancel.mp ?_,
    fun X => ((flat (tUnit A)).map_epic (m X)).cancel.mp ?_⟩
  · rw [← long_nat, ← short_nat, ha]
  · rw [← one_nat, hu]
    exact (T.unit_nat ..).symm

end Wk

variable [Abel D] {F G : ModFun S T}

/-- Kernel and cokernel rows of a module transformation. -/
structure KCRows (u : ModTrans F G) where
  K : ModFun S T
  i : ModTrans K F
  ker (X) : ExactA (i.app X) (u.app X)
  mono (X) : (i.app X).Monic
  Q : ModFun S T
  p : ModTrans G Q
  coker (X) : ExactA (u.app X) (p.app X)
  epi (X) : (p.app X).Epic

open Wk in
theorem KCRows.exists_rows (u : ModTrans F G) (h : Flat T) :
    Nonempty (KCRows u) := by
  let t : Mor (ofMod F) (ofMod G) := ⟨u.toAT, u.natural_move⟩
  let K := Ker.std t
  let Q := Coker.std t
  let i := K.incl h
  let p := Q.proj h
  have mono (X) : (app i X).Monic := (K.1 X).mono
  have epi (X) : (app p X).Epic := (Q.1 X).epi
  exact ⟨⟨Wk.mod _ (strong_of_monic i mono (strong_ofMod F)),
    ⟨i.1,i.2⟩, fun X => (K.1 X).ker, mono,
    Wk.mod _ (strong_of_epic p h epi (strong_ofMod G)),
    ⟨p.1,p.2⟩, fun X => (Q.1 X).coker, epi⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
