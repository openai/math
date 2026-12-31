module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.FuseProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.FuseCenter

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.BlowupAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Center

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Burner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Cutwater
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.High

/-!
# Supply joint loose models for Burner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Crewed

namespace Model

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {L X Y : Model O T} {N : Precision S}

lemma oil_base [BodyAPI R] (A : Ordnance S) (h : O.Valid) :
    (A.trivial O).Polarized ∧ (A.trivial O).Loose A.N := by
  obtain ⟨m,b⟩ := (A.tendsto_withFloor.eventually (BodyAPI.body S)).exists
  exact ⟨(b.root _ h).1.toPolarized,(b.root _ h).2⟩

end Model

namespace Shape.Rattle

open Exchange

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {o : r.Spark A} [LandAPI S]

lemma steps (iv : Invariant) (w : o.Valid) (z : r.Hot)
    {M : Model (Layer.plain S 1) A.T} (hb : IsBlowup (z.hub o) M.map) :
    Steps A.T A.N M.jobLift := by
  let p := vane A.T A.N M.jobLift 0
  have ⟨hc,ho⟩ : Charted p.space ∧ IsOpenMap (ptMap p.src) := by
    let u : Reframe ((Layer.plain S 1).level : ℕ∞) (gust A.T A.N M.jobLift 0) :=
      ⟨fun _ x _ => x, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩
    have ⟨hu,huo,_⟩ := LandAPI.wind (S := S) hb.domain
    have ⟨hc,ho⟩ := (LandAPI.fresh u).toAiry.arr hu
    change Charted u.gd.arr ∧ IsOpenMap (ptMap (u.gd.src ≫ prod.fst))
    rw [ptMap_comp']
    exact ⟨hc,huo.comp ho⟩
  have e : (z.hub o).pull p.dst = ((z.hub o).pull M.map).pull p.src := by
    rw [z.hub_eq w]
    ext B x : 1
    exact (z.wheel_keeps _ w iv _ _ x.fits _ rfl).symm
  refine ⟨0,(hb.universal p.dst (.inl hc) ?_ ?_).exists⟩
  · rw [e]
    exact hb.principal.pull _
  · rw [e,QIdeal.good_pull]
    exact hb.dense.preimage ho

end Shape.Rattle

section

variable {R : Roster} [AmpleAPI] [ChartedAPI R.k] [BlowupAPI]
  [BodyAPI R] [Brooke.Bay R] [KiteAPI R] [∀ S : Shape R, LandAPI S]

theorem burn_joint {S : Shape R} {r : S.Rattle} {A : Ordnance S} {o : r.Spark A} (w : o.Valid) :
    ∃ f : Shape.Rattle.Fuel o, f.Sound ∧ IsBlowup (∏ z : r.Hot, z.hub o) f.M.map := by
  have d : Shape.Rattle.Draft w := {
    invariant := Exchange.invariant
    affine := Layer.water_affine _
    base := Model.oil_base A (Layer.water_valid ..)
    joint := by
      intro M N I J l r
      obtain ⟨Z,p,q,t⟩ := Model.fuse l.polarized r.polarized l.loose r.loose
      refine ⟨Z,⟨p,q,?_,t.blowup p.toValid (Layer.plain_pqp ..)
        l.vertical r.vertical l.blowup r.blowup⟩,t.left,t.right⟩
      rw [QIdeal.good_mul]
      exact Set.subset_inter l.vertical r.vertical
    lift := fun z {_} p hb => p.toValid.loose_of_steps
      (Shape.Rattle.steps Exchange.invariant w z hb) }
  exact d.fuel

theorem fuelAPI : FuelAPI R where
  exists_sound w := by
    obtain ⟨f,h,_⟩ := burn_joint w
    exact ⟨f,h⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
