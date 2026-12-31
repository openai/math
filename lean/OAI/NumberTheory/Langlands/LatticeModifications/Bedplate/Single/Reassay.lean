module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenAssay
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Single
import OAI.NumberTheory.Langlands.LatticeModifications.Meet
import OAI.NumberTheory.Langlands.Cuts.LayerCut
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Widening across a non-covering pencil via single-price determination
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open _root_.CategoryTheory Probe DG Graph

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {s : Lab.Stencil σ ι}
    {G : Graph} {S T : Bedplate L G} {r t c : ℝ}
    {H : Heart} {A : Mint H} {R R' : Roll G (Line ℚ d) H.C} {u : R.Thread R'}
    {θ : S.C ⟶ T.C} {f : Light T.C A.metal d} {g : Light S.C A.metal d}

set_option backward.isDefEq.lazyProjDelta false in
lemma Single.reassay [PricingAPI] [PrismLaw] (a : S.Single)
    (w : S.Widening T r θ) (m : A.Good c) (h : u.Casing)
    (meet : ∃ z ∈ upper, s.route z ∈ L.tube)
    (hf : Light.Shines f L s T.price t)
    (hg : Light.Shines g L s S.price (r * t))
    {q : T.gen ⟶ S.gen.post θ.h} (p : Widen.Pinned q)
    (x : (R.post A.up).Frame ((T.gen.post f.h).post (A.metal.portrait d).view))
    (y : (R'.post A.up).Frame ((S.gen.post g.h).post (A.metal.portrait d).view)) :
    θ ≫ f = g ∧ ∃ i : θ.h ⋙ f.h ≅ g.h,
      (u.post A.up).Through x y ((Rep.postF (A.metal.portrait d).view).map
        ((Rep.postF f.h).map q ≫ (S.gen.postIso i).hom)) := by
  have mx := Light.lit x m.metal h.high
  have my := Light.lit y m.metal h.high'
  have pair : S.PairCharts T r f g := by
    intro i j
    obtain ⟨z,b,c,u⟩ := hf.squeeze m.metal meet (mx i) (mx j)
    exact ⟨_,c,_,_,_, (hf b c).shows m.metal, (hg b c).shows m.metal, u⟩
  obtain ⟨i,ci⟩ := h.reassay x y m w p pair
  obtain ⟨z,b,e⟩ := meet
  have n : ∀ j k, (A.metal.probe d).NoNeg (g.h.obj (S.gen.obj j)) (g.h.obj (S.gen.obj k)) := by
    intro j k
    obtain ⟨_,h',k',X,Y⟩ := hg.squeeze m.metal ⟨z,b,e⟩ (my j) (my k)
    have d := (hg h' k').shows m.metal
    exact Cuts.noNeg _ (d.high_iff.mpr X.1) (d.low_iff.mpr Y.2)
  obtain ⟨d,l,o⟩ := a.unique e (by exact (Probe.complete ..).direct)
    ((w.shows e).trans ((hf b e).shows m.metal)).bounded
    ((hg b e).shows m.metal).bounded (S.gen.postIso (DMap.hComp θ f) ≪≫ i) n
  refine ⟨d,(DMap.hComp θ f).symm ≪≫ l,?_⟩
  have eq : (S.gen.postIso ((DMap.hComp θ f).symm ≪≫ l)).hom = i.hom := by
    ext j
    change (DMap.hComp θ f).inv.app _ ≫ l.hom.app (S.gen.obj j) = _
    rw [o]
    exact Iso.inv_hom_id_app_assoc _ _ _
  rwa [eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
