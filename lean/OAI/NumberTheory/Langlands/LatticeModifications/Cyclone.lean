module

public import OAI.NumberTheory.Langlands.LatticeModifications.SextantGust
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Breeze
public import OAI.NumberTheory.Langlands.AG.EQC.Quire

/-!
# Gathering the gusts into a Breeze
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace uAtlas
open _root_.OAI.NumberTheory.Langlands.Witt isoJet
variable [Finite E] {σ : E ≃ E} {m : ℕ∞} (h : Room w 1 m)

variable {x y : (uAtlas p k σ w 1) A} {r : ((action p k σ h).gd).arr A}

variable (b : Polygon w)

variable (p k σ)

def sunup : westWind p k σ h b ⟶ eastWind p k σ h b :=
  EQC.ofPerfect p ((QC.pull (atlasPath p k w σ)).map (b.horizon p k))
    fun _ _ _ _ _ => horizon_gauge h b

abbrev packWest : EQC.Bund ((action p k σ h).gd) :=
  ⟨westWind p k σ h b,(lat.film_rank _).isBundle⟩

abbrev squall : EQC ((action p k σ h).gd) :=
  EQC.homObj (packWest p k σ h b) (eastWind p k σ h b)

def breeze (a : Mosaic w) : a.Breeze ((action p k σ h).gd) (atlasPath p k w σ) where
  w := (EQC.quire (fun i : a.Block => squall p k σ h i.val)).wind
  heading {A x y r} e := by
    funext i
    change (squall p k σ h i.val).act e ((a.heading p k).eval x.path i) = _
    apply QC.happ_ext
    intro t
    obtain ⟨t,rfl⟩ := ((westWind p k σ h i.val).act_bij e).2 t
    exact (EQC.happ_act (packWest p k σ h i.val) (eastWind p k σ h i.val) e ((a.heading p k).eval x.path i) t).trans
      ((sunup p k σ h i.val).app_act e t).symm
  low e t _ ht i := lay_gauge h i.val e (ht i)
    (EQC.happ_act (packWest p k σ h i.val) (eastWind p k σ h i.val) e (t i))

variable {p k σ} [PerfectRing A p]

lemma breeze_spec (a : Mosaic w) (e : ((action p k σ h).gd).Edge r x y) {g}
    (j : Imprint ((passportDry p k σ h).app r) g)
    (t : (a.sextant p k).obj x.path) (i : a.Block) (vw ve vw' ve')
    (sw : Subtype.val vw' = MatUnit.aut (g i.val.factor) (Subtype.val vw))
    (se : Subtype.val ve' = MatUnit.aut (g i.val.factor) (Subtype.val ve))
    (pre : QC.happ (t i) (i.val.west x.path vw) = i.val.east x.path ve) :
    QC.happ ((breeze p k σ h a).w.act e t i) (i.val.west y.path vw') = i.val.east y.path ve' := by
  obtain ⟨u,tu,hu⟩ := seatLift h (seatWest p k σ i.val) e j vw
  obtain ⟨v,tv,hv⟩ := seatLift h (seatArc p k σ i.val 0) e j ve
  obtain rfl : u = vw' := Subtype.ext (hu.trans sw.symm)
  obtain rfl : v = ve' := Subtype.ext (hv.trans se.symm)
  exact (congrArg _ tu.symm).trans
    ((EQC.happ_act (packWest p k σ h i.val) (eastWind p k σ h i.val) e (t i) _).trans
      ((congrArg _ pre).trans tv))

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
