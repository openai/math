module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.SatRadio

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
variable {c : S.Center} {m : c.Chronicle} {A : Ordnance S}
    {d : A.D.Compass} {n : ℕ+} {U : Set A.D.Stone} {X : A.Rig}
    {u : EStamp X.farm.gd}
    {w : Trace c X u}
variable {F : FieldOver R.toGround} {C : Scene S F} {t : Tag R.p F.K}
    {h : ∀ j, C.tag j = t} {z : unitBall F.K}

lemma Switch.billing (s : Switch m A d n) {I W}
    (res : Residence c C t h I W)
    (hw : Stock m d n U X u w) (active : A.Active C z)
    (x : C.Framed) {l y} (arr : X.M.Arrived X.r z x.pilot l y) :
    w.Aims I y (lens W (d.roots U) ((n:ℕ)*A.depth) x.strings l) := by
  obtain ⟨ρ,hρ,rfl⟩ := hw.signal
  have ht : C.At (A.T.eval z) := by
    obtain ⟨e,he⟩ := active.compatible
    convert he using 1
    funext i
    simp [Trait.offset,s.usable.exactOnly,Precision.exactOnly,Precision.power]
  refine aims hρ (s.trade.coin hw.price).fixed res
    (mul_nonneg (Nat.cast_nonneg _) A.positive.le) ht arr ?_
  intro r hr
  have a := read_div (s.epoch.cal active X) x arr hw.vert hr
  rw [s.trade.read hw.price active t h] at a
  exact a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
