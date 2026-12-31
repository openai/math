module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Dot
public import OAI.NumberTheory.Langlands.AG.Dormant.Exponential

/-! # Testing matches -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  [GD.FloorAPI R.k] [ChartedAPI R.k]
  {b : Prop} (n : ℕ)

namespace Dot
variable (d : C.Dot b)

abbrev showRun := run d.i d.z.set

lemma cost {L x} (h : EPicR.cls L = d.i.Q.value d.z x) :
    (d.pane n).price L = d.showRun (expPart n x) := by
  change _ • price d.i d.z (EPicR.cls L) ^ n = d.showRun (_ • _ ^ n)
  rw [h,price_value,map_rat_smul,map_pow]
  rfl

lemma seen {L x} (h : EPicR.cls L = d.i.Q.value d.z x) :
    Seen (d.pane n) L := ⟨x,h.symm⟩

variable [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [TriangleAPI.{max 1 u} R.k]
  [Forge (C.scan b n)] [Confluent (C.scan b n)]

lemma test {w P} (h : (d.i.spot d.z).Match (d.i.Q.value d.z) n w P) :
    effect (d.start n) w = shade (d.start n) (d.showRun P) := by
  induction h with
  | line L h e =>
    rw [← d.cost n e]
    exact effect_line (d.start n) h (d.seen n e)
  | @slice L s h x y e f =>
    have g : EPicR.cls (L.mul s.L) = d.i.Q.value d.z (x + y) := by
      rw [map_add,← e,← f]; simp [EPicR.cls]
    rw [map_sub,← d.cost n e,← d.cost n g]
    exact effect_slice (d.start n) ((extremes (C:=C) (b:=b) n).symm.imp
      (fun q => q _) (fun q => q _)) (d.seen n e) (d.seen n f) h
  | zero => simp
  | add _ _ e f => rw [map_add,map_add,map_add,e,f]
  | smul _ _ e => rw [map_smul,map_rat_smul,map_smul,e]

lemma impossible (h : (d.i.spot d.z).Match (d.i.Q.value d.z) n 0 d.P) : False := by
  obtain ⟨_,u,r⟩ := shade_zero ((d.test n h).symm.trans (map_zero _))
  exact d.no_tick n _ u r

end Dot
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
