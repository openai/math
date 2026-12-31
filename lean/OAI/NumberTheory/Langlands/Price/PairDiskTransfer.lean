module

public import OAI.NumberTheory.Langlands.Price.RelationAnalytic
public import OAI.NumberTheory.Langlands.Price.PairLike
import OAI.NumberTheory.Langlands.Price.VertexQuiver
import OAI.NumberTheory.Langlands.Price.Complete
import Mathlib.RingTheory.Finiteness.Basic
import OAI.NumberTheory.Langlands.TriCat.StableImage

/-!
# Transporting the pairing disk criterion
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C D C' D' : TriCat.{0}}

private lemma display_holo {p : ℂ → Price C} {q : ℂ → Price D} {F : C ⥤ D}
    (h : ∀ z, (p z).Display (q z) F) {s : Set ℂ} (e : HoloOn q s) :
    HoloOn p s where
  continuousOn z hz := by
    apply EMetric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [EMetric.tendsto_nhds.mp (e.continuousOn z hz) r hr] with w hw
    obtain ⟨a,cl,lt⟩ := edist_lt_iff.mp hw
    exact edist_lt_iff.mpr ⟨a,(h w).close (h z) cl,lt⟩
  differentiableOn X := (e.differentiableOn (F.obj X)).congr (fun z _ => ((h z).charge X).symm)
  finite z hz := by
    obtain ⟨V,fg,v⟩ := e.finite z hz
    let f : (D → ℂ) →ₗ[ℂ] (C → ℂ) :=
      ⟨⟨fun g X => g (F.obj X), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact ⟨V.map f, fg.map f, v.mono (fun w hw => ⟨_,hw,funext ((h w).charge)⟩)⟩

namespace PairDisk

variable {A : TriCat} {F : C ⥤ A} {G : D ⥤ A}

lemma of_like {B : TriCat} {K : C ⥤ B} {L : D ⥤ B}
    (h : PairDisk K L) (u : PairLike F G K L) : PairDisk F G := by
  intro p q z r hr hp hq b y hy cp cq n l m
  exact (u.bound ..).mpr (h hr hp hq (fun w hw => (u.bound ..).mp (b w hw))
    y hy cp cq ((u.null ..).mp n) l m)

lemma of_pre {L : C' ⥤ C} {M : D' ⥤ D} [L.IsEquivalence] [M.IsEquivalence]
    (el : TriCat.Exact L) (em : TriCat.Exact M)
    (h : PairDisk (L ⋙ F) (M ⋙ G)) : PairDisk F G := by
  intro p q z r hr hp hq b y hy cp cq n l m
  have a w := ((p w).restricts_equivalence el).display
  have d w := ((q w).restricts_equivalence em).display
  have t := h hr (display_holo a hp) (display_holo d hq)
    (fun w hw _ _ _ x y => b w hw ((a w).high_iff.mpr x) ((d w).low_iff.mpr y))
    y hy ((a y).complete cp) ((d y).complete cq) (n.pre (a y).mapBounded (d y).mapBounded)
    (fun w hw => (a y).close (a w) (l w hw)) (fun w hw => (d y).close (d w) (m w hw))
  intro u X Y x y f
  let i := L.objObjPreimageIso X
  let j := M.objObjPreimageIso Y
  rw [← cancel_epi (F.map i.hom), ← cancel_mono (G.map j.inv)]
  erw [Limits.comp_zero, Limits.zero_comp]
  exact t ((a z).high_iff.mp ((p z).high_iso x i.symm)) ((d z).low_iff.mp ((q z).low_iso y j.symm)) _

lemma inverseExact {L : C' ⥤ C} [L.IsEquivalence] (el : TriCat.Exact L) :
    TriCat.Exact L.asEquivalence.inverse :=
  fun _ _ _ _ _ t => el.reflect_tri (((TriCat.exact_id C).of_iso L.asEquivalence.counitIso.symm) t)

lemma pre {L : C' ⥤ C} {M : D' ⥤ D} [L.IsEquivalence] [M.IsEquivalence]
    (h : PairDisk F G) (el : TriCat.Exact L) (em : TriCat.Exact M) :
    PairDisk (L ⋙ F) (M ⋙ G) :=
  of_pre (inverseExact el) (inverseExact em) (h.of_like (PairLike.iso
    (Functor.isoWhiskerRight L.asEquivalence.counitIso F)
    (Functor.isoWhiskerRight M.asEquivalence.counitIso G)))

end PairDisk
end OAI.NumberTheory.Langlands.Price
