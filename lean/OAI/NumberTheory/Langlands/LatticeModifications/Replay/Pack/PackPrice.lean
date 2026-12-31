module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BiproSum

/-! # Prices and splittings -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack

open CategoryTheory Limits

variable {C : TriCat.{0}} {V W : C} {J : Type} [Fintype J] (p : Pack V J)

lemma charge {G : Type*} [AddCommGroup G] {q : C → G} (h : IsCharge q) :
    q V = ∑ j, q (p.obj j) :=
  h.biproData p.data

lemma high (Q : Cuts C) (a : ℝ) : Q.High a V ↔ ∀ j, Q.High a (p.obj j) := by
  refine ⟨fun h j => Q.high_of_orth fun _ y f => ?_,
    fun h => Q.high_of_orth fun _ y _ => p.ext_out (fun j => ?_)⟩
  · rw [← Category.id_comp f, ← p.same j, Category.assoc, Q.orth h y (p.proj j ≫ f),
      comp_zero]
  · exact (Q.orth (h j) y _).trans comp_zero.symm

lemma ext_in {a b : W ⟶ V} (h : ∀ j, a ≫ p.proj j = b ≫ p.proj j) : a = b :=
  @BiproData.ext_in _ _ _ p.data _ (C.pack W) a b h

lemma low (Q : Cuts C) (a : ℝ) : Q.Low a V ↔ ∀ j, Q.Low a (p.obj j) := by
  refine ⟨fun h j => Q.low_of_orth fun _ y f => ?_,
    fun h => Q.low_of_orth fun _ y _ => p.ext_in (fun j => ?_)⟩
  · rw [← Category.comp_id f, ← p.same j, ← Category.assoc, Q.orth y h (f ≫ p.incl j),
      zero_comp]
  · exact (Q.orth y (h j) _).trans zero_comp.symm

lemma icc (Q : Cuts C) (a b : ℝ) : Q.Icc a b V ↔ ∀ j, Q.Icc a b (p.obj j) :=
  ⟨fun h j => ⟨fun _ e => (p.high ..).mp (h.1 e) j, (p.low ..).mp h.2 j⟩,
   fun h => ⟨fun _ e => (p.high ..).mpr (fun j => (h j).1 e), (p.low ..).mpr (fun j => (h j).2)⟩⟩

variable (P : Price C)

lemma mass : P.mass V = ∑ j, P.mass (p.obj j) :=
  P.mass_biproData p.data

lemma r (a : ℝ) : P.r a V = ∑ j, P.r a (p.obj j) :=
  P.r_biproData a p.data

lemma rk (a : ℝ) (q : Pack W J) (f : ∀ j, p.obj j ⟶ q.obj j)
    (g : V ⟶ W) (h : ∀ j, p.incl j ≫ g = f j ≫ q.incl j) :
    P.rk a g = ∑ j, P.rk a (f j) :=
  P.rk_biproData a p.data q.data (fun j => C.packMor (f j)) (C.packMor g) h

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack
