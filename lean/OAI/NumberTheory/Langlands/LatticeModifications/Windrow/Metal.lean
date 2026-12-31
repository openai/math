module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Cross
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.Price.Factor

/-! # Thinness at the metal -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG

variable [Db.Law] {A : Ac.{0}} [Tensor A] (H : Ac.{0}) [QLinear H] [Abel H] [Measured H]

local notation "P" => Db.price H

public lemma metal (s : Play (Db H) A) {w : A → ℝ}
    (f : ∀ a, (P).Factor (P) (s.obj a).ob (w a)) : Thin s := by
  have h v x : (P).Ioc (-1/2) (-1/2+1) ((word s v).ob ((Db.up H).obj x)) := by
    induction v with
    | nil => exact Db.lands H x
    | cons a _ ih => exact ⟨(f a).high ih.1,(f a).low ih.2⟩
  exact fun v u => (Db.Law.control H _).noNeg fun x y =>
    (P).noNeg_heart ⟨_,h v x⟩ ⟨_,h u y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
