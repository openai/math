module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Inflate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Gale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly

/-!
# The drift criterion for satellite paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Deck
open scoped Matrix

variable {l : ℕ∞} {f : Fan S} {O : Layer S} {D : Setting R} {r : Reading D O}
variable {Y : Deck O S.Rung}

def spiral (f : Fan S) (Y : Deck O S.Rung) (hl : 0 < (O.level : ℕ∞)) : Y.Drift where
  app z := gust hl f (Y.t.app z.2.1) (light z.1.actor z.2.2) (Y.vec.app z.2.1)
  naturality φ z := by
    refine Eq.trans ?_ (gust_map ..).symm
    erw [light_map, ← Y.t.naturality, ← Y.vec.naturality]
    rfl

lemma proj_changeWB (hl : 0 < l) (a : S.Changes F.osc.WB) (i : S.Panel) :
    (proj F.osc.bar).mapMatrix ((changeWB l a).lead hl i) =
      (edge i).rim (Gauge.map (ε F) (socket a i)) := by
  rw [changeWB,proj_lead]
  refine congrArg (fun g => (edge i).rim (Gauge.map g (socket a i))) (show
    (WittVector.constantCoeff.comp (R.unjet F.osc.bar)).comp (castWB R F) = ε F from ?_)
  ext w : 1
  rw [RingHom.comp_apply,RingHom.comp_apply,unjet_castWB]; rfl

variable {e : Season f F} {ct : Y.Activation r e.C} {T : Trait S} {N : Precision S}

private lemma divides {x : F.osc.bar} {u : unitBall F.K}
    (h : ‖(x : F.K)‖ ≤ ‖u‖) :
    ∃ c, x = F.admitBar u * F.admitBar c := by
  let v : unitBall F.K := ⟨x, h.trans u.2⟩
  obtain ⟨c,hc⟩ := ball_dvd (x:=u) (y:=v) h
  exact ⟨c,congrArg Subtype.val hc⟩

lemma spiral_expected (hl : 0 < (O.level : ℕ∞)) (h : e.Active T N)
    (ht : ct.t = e.t) :
    Expected ((spiral f Y hl).crest ct) := by
  intro K _ b j U δ x z d u v a he agree tra drift
  refine ⟨⟨he,agree⟩,?_⟩
  intro s dressed
  obtain ⟨a',tra',eq⟩ := dressed.transfer
  obtain rfl := tra.unique tra'
  have param : proj F.osc.bar (Y.t.app (x.spot z)) = F.admitBar e.t :=
    (x.t_bar (z:=z)).trans (congrArg F.admitBar ht)
  apply gust_correct hl F.admitBar param s.actor (Y.vec.app (x.spot z))
    (fun i => F.admitBar (v i))
  intro i j
  rw [eq,proj_changeWB]
  apply divides
  exact (drift i j).trans (oil_norm h i)


lemma Inflates.loft {P : Y.Spar} {hl : 0 < (O.level : ℕ∞)}
    (lift : Inflates P hl f T N)
    (h : e.Active T N) (lit : Lit T N ct) :
    (spiral f Y hl).Loft ct P := by
  intro A _ _ φ loc x hx a ha w
  obtain ⟨p,s,k,⟨hb,ly⟩,vy⟩ := lift.active h lit φ loc x hx a.fits ha w
  refine ⟨p,s,k,?_,vy⟩
  simp [Deck.rawBase, ly]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
