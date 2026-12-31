module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Guys
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

/-! # Detecting at unit probes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Limits Filter

namespace Test

variable {ι : Type} {S : Test ι}

-- For an additive source, equality at any packet of positive rank
-- determines equality at all packets of that label.
lemma sifts (r : S.Ranked) {C : Type} [Category* C] [Preadditive C]
    {F G : S.T.Obj ⥤ C} [F.Additive] (f g : F ⟶ G)
    {a b : S.Packet} (lab : S.label a = S.label b) (pos : 0 < S.rank a)
    (e : f.app (S.gen.obj a) = g.app (S.gen.obj a)) :
    f.app (S.gen.obj b) = g.app (S.gen.obj b) := by
  refine r.of_rank_pos (p := fun x => f.app x = g.app x) ?_ ?_ lab pos e
  · intro X Y h he
    calc
      _ = F.map h.i ≫ F.map h.r ≫ f.app X := by rw [← Category.assoc, ← F.map_comp, h.retract]; simp
      _ = g.app X := by
        rw [f.naturality, he, ← g.naturality, ← Category.assoc, ← F.map_comp, h.retract]
        simp
  · intro X Y hx hy
    have e' : 𝟙 (F.obj (X ⊞ Y)) =
        F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
    rw [← Category.id_comp (f.app _), ← Category.id_comp (g.app _), e']
    simp only [Preadditive.add_comp, Category.assoc, f.naturality, g.naturality,
      hx, hy]

lemma sift (r : S.Ranked) {J : Type} (a : J → S.Packet)
    (rich : ∀ x, ∃ j, S.label (a j) = x ∧ S.rank (a j) = 1)
    {C : DGCat.{0}} {X Y : (S.Rep C).Obj} (f g : X ⟶ Y)
    (h : ∀ᶠ u in S.high, ∀ j, a j = u → S.rank u = 1 →
      ((S.observe C).map f).app u = ((S.observe C).map g).app u) :
    ∀ᶠ u in S.high, ((S.observe C).map f).app u = ((S.observe C).map g).app u := by
  obtain ⟨x, t⟩ := h
  refine ⟨x, fun b hb => ?_⟩
  obtain ⟨j, e, one⟩ := rich (S.label b)
  have : ((underlying S.T C).obj X).Additive := inferInstanceAs X.h.Additive
  apply sifts r ((underlying S.T C).map f) ((underlying S.T C).map g) e (one.symm ▸ zero_lt_one)
  exact t _ (by rw [e]; exact hb) j rfl one

end Test

namespace FullTest
open Supply Emission

class Interop : Prop where
  joint {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) (x) :
    ∃ j : Joint P π, (studio P π).test.label j.right = x ∧ (studio P π).test.rank j.right = 1

end FullTest
end OAI.NumberTheory.Langlands.LatticeModifications
