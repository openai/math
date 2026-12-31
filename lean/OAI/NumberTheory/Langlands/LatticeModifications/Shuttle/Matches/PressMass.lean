module
import OAI.NumberTheory.Langlands.CpxCost

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.RayCost
public import OAI.NumberTheory.Langlands.DG.Db.IntegerShows

/-!
# Transporting mass along prints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Db

variable [Db.Law]
variable {A : Ac.{0}} [Abel A] [QLinear A] [Measured A]
variable {B : Ac.{0}} [Abel B] [QLinear B] [Measured B]
variable {e : AF A B} {F : (Db A).Obj ⥤ (Db B).Obj}

structure Weight (m : (Db A).Obj → ℝ) : Prop where
  turn (X Y : (Db A).Obj) (n : ℤ) (i : (Db A).triCat.shift X n ≅ Y) : m X = m Y
  cut {q X Y Z} (h : (price A).IsCut q X Y Z) : m Y = m X + m Z

namespace Weight

variable {m n : (Db A).Obj → ℝ} (a : Weight m) (b : Weight n)

lemma scale (a : Weight m) (c : ℝ) : Weight (fun X => c * m X) where
  turn X Y n i := congrArg _ (a.turn X Y n i)
  cut h := by rw [a.cut h, mul_add]

include a b

lemma le (h : ∀ X, m ((up A).obj X) ≤ n ((up A).obj X)) :
    ∀ X, m X ≤ n X := by
  refine (price A).by_hearts (R := fun X => m X ≤ n X) base ?_ ?_
  · intro k X Y i
    obtain ⟨Z,⟨u⟩⟩ := lifts_unit X
    let j := (TriCat.shift_iso u k).some ≪≫ i
    rw [← a.turn _ _ k j, ← b.turn _ _ k j]
    exact h _
  · intro _ _ _ _ g u v
    rw [a.cut g, b.cut g]
    exact add_le_add u v

end Weight

lemma mass_weight : Weight (price A).mass where
  turn X Y n i := by rw [← (price A).mass_iso i, Price.mass_intShift]
  cut := (price A).mass_split

namespace Print

lemma high_low (p : Print e F) (r : ℝ) (X) :
    ((price A).High r X → (price B).High r (F.obj X)) ∧
    ((price A).Low r X → (price B).Low r (F.obj X)) :=
  Db.high_low p.t.exact
    (fun V => (integral B).pure_iHeart ⟨_, p.t.band (lands _ V)⟩) r X

lemma weight (p : Print e F) : Weight (fun X => (price B).mass (F.obj X)) where
  turn X _ n i := mass_weight.turn _ _ n
    ((p.t.exact.shift X n).some.symm ≪≫ F.mapIso i)
  cut h := mass_weight.cut ⟨(high_low p _ _).1 h.high, (high_low p _ _).2 h.low,
    h.ext.map p.t.exact⟩

lemma bound (p : Print e F) {c : ℝ} (h : ∀ X, len B (e X) ≤ c * len A X) :
    ∀ X, (price B).mass (F.obj X) ≤ c * (price A).mass X :=
  p.weight.le (mass_weight.scale c) (by simpa only [p.up_mass, Db.up_mass])

end Print
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
