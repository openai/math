module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Droplet

/-!
Raw orbit wheels.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


lemma ceiling {k : Type} [Field k] {X : Space k} {m} (d : DimLE X m) :
    AG.dim X ≠ ⊤ := ne_top_of_le_ne_top (by
      cases m with
      | ofNat n => exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)).ne
      | negSucc _ => exact bot_ne_top) d

namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Tidy] [S.River]

variable [S.Hall] [OrbitLow R.p R.k R.n R.E] [SceneAPI R.k]
variable {l : ℕ} [NeZero l]

variable {X : Space R.k} {G : GD X} {p : X ⟶ S.atlas l} {P : G.Map (S.gd l) p}
variable (c : Charted X) (d : DimLE X (S.overhead l)) (g : G.Fresh) (hp : P.Cart)
include c d g hp

lemma wheel_gen (x : X (.of _ R.k)) :
    ∃ z, Reach G (ratPt x) z ∧ iDim z = S.overhead l ∧
      ∃ v, IsClosed v ∧ (S.gd l).Stable v ∧ bound v (S.overhead l) ∧
        ptMap p (ratPt x) ∈ v := by
  have ca := (S.atlas_pqp l).charted
  let u := {y | Reach G (ratPt x) y}
  let v := closure (ptMap p '' closure u)
  have st : (S.gd l).Stable v := stable_closure ca (Reframe.fresh (S.atlasAct _)).toAiry
    (hp.image (stable_closure c g.toAiry Reach.stable))
  have mem : ptMap p (ratPt x) ∈ v := subset_closure ⟨_,subset_closure Reach.refl,rfl⟩
  obtain ⟨z,r,e⟩ := top_orbit c g x
  have gen : IsGenericPoint (ptMap p z) v := e.image (continuous_ptMap p)
  have bv : bound v (iDim z) := by
    intro y hy
    unfold iDim
    exact Int.ofNat_le.mpr (ENat.toNat_le_toNat
      ((dimCl_le (gen.specializes hy)).trans (c.dimCl_map_le ca p z))
      (dimCl_ne_top_of_dim (ceiling d) _))
  have le := d.iDim_le z
  refine ⟨z,r,le.antisymm ?_,v,isClosed_closure,st,fun y hy => (bv y hy).trans le,mem⟩
  by_contra! t
  exact S.rain_lower isClosed_closure st ⟨_,mem⟩ (fun y hy => (bv y hy).trans (by omega))

lemma wheel [IrreducibleSpace X.Pt]
    (x y : X (.of _ R.k)) : ∃ a, G.Edge a x y := by
  have := c.t0
  have := c.quasiSober
  have iu : IsIrreducible (Set.univ : Set X.Pt) := IrreducibleSpace.isIrreducible_univ _
  let z := iu.genericPoint
  have gz := iu.isGenericPoint_genericPoint isClosed_univ
  have turn (x : X (.of _ R.k)) : Reach G (ratPt x) z := by
    obtain ⟨w,r,t,-⟩ := S.wheel_gen c d g hp x
    have : z = w := by
      by_contra hn
      have := iDim_lt (ceiling d) (lt_of_le_of_ne (gz.specializes (Set.mem_univ w)) hn)
      have := d.iDim_le iu.genericPoint; omega
    rwa [this]
  exact ((turn x).trans (turn y).symm).edge c g.toAiry

variable [ClosedMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]

lemma wheel_badge (x : X (.of _ R.k)) (y : S.atlas ⊤ (.of _ R.k))
    (e : (S.forget le_top).app y = p.app x) :
    ∃ b : Badge S (.of _ R.k), b.data = y := by
  obtain ⟨_,_,_,_,cv,st,bv,h⟩ := S.wheel_gen c d g hp x
  refine S.beacon cv st (fun y hy => (bv y hy).trans (by omega)) (VClosed.field _) y ?_
  intro v
  rw [e, show v = ⊥ from Subsingleton.elim ..]
  rw [ptMap_ratPt] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
