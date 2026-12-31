module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.Transmission.PictureTrans
public import OAI.NumberTheory.Langlands.BandDef
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureRaw
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Regular

/-! Fixed-slot compatibility with the target diagonal. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.Transmission

open DG _root_.CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} [BUP.Law] [U.CI]
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {K : BUP U (fun _ => C)} {L : BUP U (fun _ => D)}
    {f : Enh C D} {F : Enh K.cat L.cat}
    {Q : Price D.triCat}

lemma bill (h : Transmission K L (fun _ => f) F)
    (n : L.MatchesNow (fun _ => Q)) (x : K.pre.Obj) (y : D.Obj)
    (e : F.ob (K.ob x) ≅ L.diagonal.obj y)
    {W : D.Obj → ℂ} {k} (w : Q.Capped W k) :
    Tendsto (fun i => W (f.ob (x.1 i))) U.f (𝓝 (W y)) := by
  let z : L.pre.Obj :=
    ⟨fun _ => y, n.bulk.mpr (DSeries.stamp_always U Q y).bulk⟩
  have i := n.exec_diagonal.obj y z (fun _ => ⟨DMap.objId _ y⟩)
  have d := n.descends (W := fun _ => W) (.of_forall fun _ => w.charge)
    (.of_forall fun _ => w.bound)
  have t : Tendsto (fun _ => W y) U.f (𝓝 (L.functional (fun _ => W) (L.ob z))) := d.tendsto z
  rw [tendsto_nhds_unique tendsto_const_nhds t]
  exact d.tendsto_of_iso ((h.object x).some ≪≫ e ≪≫ i.some)

public lemma diagonal (h : Transmission K L (fun _ => f) F)
    (n : L.MatchesNow (fun _ => Q)) (c : Q.Complete)
    {A : DGCat.{0}} {a : A ⟶ C} {b : A ⟶ K.cat}
    (s : K.Exec (fun _ => a) b) :
    ∃ G : Enh D L.cat,
      Q.Display (L.nowPrice (fun _ => Q) n.priced) G.h ∧
      b ≫ DMap.mk F = a ≫ DMap.mk f ≫ DMap.mk G ∧
      (∀ (x : K.pre.Obj) y, (F.ob (K.ob x) ≅ G.ob y) →
        Tendsto (fun i => Q.fare (f.ob (x.1 i))) U.f (𝓝 (Q.fare y)) ∧
        ∀ (W : D.Obj → ℂ) k, Q.Capped W k →
          Tendsto (fun i => W (f.ob (x.1 i))) U.f (𝓝 (W y))) := by
  have d := DMap.shows_one.mp (n.diagonal_shows c.regular)
  refine ⟨L.diagonal.rep,d, ?_, fun x y e => ⟨?_, fun _ _ w => h.bill n x y e w⟩⟩
  · rw [DMap.mk_rep, ← Category.assoc]
    apply (h.via.after s).unique
    simpa only [Category.comp_id] using n.exec_diagonal.pre (a ≫ DMap.mk f)
  · have eq : (L.nowPrice (fun _ => Q) n.priced).fare (L.diagonal.obj y) = Q.fare y :=
      fare_eq_of_r fun p => d.r p y
    rw [← eq]
    exact h.limit n e

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.Transmission
