module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Antenna
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Network
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClipBalance

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {A : Ordnance S} {X : A.Rig} {c : S.Center} {n : ℕ+}
    {U : Set A.D.Stone}

lemma priced_medium {L : c.Latch A.T n}
    (tells : L.Tells) (solid : A.T.Solid)
    {e} (h : L.Priced U X e) :
    ∃ u : EStamp X.farm.gd, ∃ v : u.Vertical X.farm.param,
      v.imprint = e ∧ Medium c X.M u n := by
  obtain ⟨-,q,W,f,_,rfl⟩ := h
  refine ⟨f.s, f.vertical, rfl, (medium_latch L tells solid).receive q.map q.unit ?_⟩
  obtain ⟨_,g,_⟩ := f.part
  have : (L.cloak.total q).ideal ≤ f.s.ideal := by
    rw [←g.ideal,EStamp.mul_ideal]
    exact fun _ _ => Ideal.mul_le_left
  exact this

lemma medium_priced {L : c.Latch A.T n}
    (tells : L.Tells) (solid : A.T.Solid) {dim} (day : X.farm.Day dim)
    {u} (v : EStamp.Vertical u X.farm.param)
    (h : L.Priced U X v.imprint) :
    Medium c X.M u n := by
  obtain ⟨_,w,e,m⟩ := priced_medium tells solid h
  exact m.weaken ((day.balance w v).mp (by rw [e, sub_self]; exact VDivR.eff_zero))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
