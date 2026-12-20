/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Box
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Plot
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bars
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

/-- Surjectivity modulo roll by leakage. -/
lemma Paints.covers {f : X.obj ⟶ₕ Y.obj} (h : Paints X Y f P 1)
    (source : Model X K L) (target : Model Y M N) {U} (mark : Marks Y U P)
    (low : K ≤ P) (mid : M ≤ P) (cover : P ⊔ L = N) :
    (⊤ : Y.Sub) ≤ U ⊔ f.range := by
  have t := h.preimage mark le_rfl
  rw [Rod.one_pull] at t
  have a := source.leak source.marks_top source.le le_rfl t low
  rw [← f.leak_image,← z.vol_sup,cover] at a
  have b := target.leak target.marks_top target.le le_rfl mark mid
  have k := Scale.R.eq_iff.mpr (a.trans b.symm)
  rw [Sub.leak_eq, Sub.leak_eq,top_sup_eq,div_left_inj' z.unit_pos.ne',sub_left_inj] at k
  rw [sup_comm]
  exact le_of_eq (Sub.eq_of_le_of_dim_ge le_top k.ge).symm

lemma Model.nilpotent (target : Model Y M N) : Y.obj.rollIm (2*z.B) = ⊥ := by
  have e := target.wind (z.plays_full p)
  suffices l : z.stroke 8 ◃ N ≤ M by
    rw [sup_of_le_left l] at e
    exact e.eq target.marks_bot
  refine (Wind.mono _ target.cover).trans ?_
  rw [Wind.sup]
  exact sup_le (z.gust_le ..) (le_trans (by rw [sea_formula]; exact le_sup_right) target.low)

lemma flood {d : z.Pulse p} {h} {f : X.obj ⟶ₕ Y.obj}
    (source : Model X K L) (target : Model Y M N)
    (pos : 0 < h) (plays : z.Plays d h)
    (low : K ≤ M ⊔ z.gust d ◃ N) (cover : M ⊔ L = N)
    (law : Paints X Y f (M ⊔ z.gust d ◃ N) 1) : f.Surjective := by
  rw [←Hom.range_eq_top_iff]
  exact top_unique (Sub.le_of_full_roll (target.nilpotent.le.trans bot_le) pos
    (law.covers source target (target.wind plays) low le_sup_left (by
      rw [sup_comm M, sup_assoc,cover,sup_of_le_right (z.gust_le ..)])))

end Boat
end OAI.NumberTheory.RankCircuits.Square
