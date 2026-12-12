module

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.TopSite.ProperExcision
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Geo.An.Etale
public import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-!
# The Betti regularity input: comparison and excision

Analytifications of separated finite type schemes satisfy the regularity
hypothesis (input `AnRegular`). Two consequences:

* Comparison between singular and sheaf cohomology. This uses
  `Geo.Betti.Comparison` and is the `ZigComparison` needed for
  the étale side.
* Proper and Nisnevich excision for singular cochains. By comparison
  we reduce to sheaf cohomology on topological spaces. For proper
  excision we use topological proper base change; for Nisnevich,
  all maps are local homeomorphisms, so one has a short exact sequence
  at the cochain level.

We start with purely topological excision and then deduce the schemes
statements by looking at (relative) complex points.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Topology Function

namespace OAI.NumberTheory.Transcendence

/-! ## Excision on spaces -/

section

variable {X Y Z W : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

namespace CxSh.Arrow

variable {A : CxSh.{0,0} (TopSite X)} {B : CxSh.{0,0} (TopSite Z)}
  {C : CxSh.{0,0} (TopSite Y)} {D : CxSh.{0,0} (TopSite W)}

lemma localHomeo_excision [TopSite.LocalSlice.{0,0}]
    {t : A.Arrow B} {l : A.Arrow C} {r : B.Arrow D} {b : C.Arrow D}
    (sq : r.comp t = b.comp l)
    (e : Excises r.base b.base t.base l.base)
    (hi : IsLocalHomeomorph t.base) (hj : IsLocalHomeomorph b.base)
    (hf : IsLocalHomeomorph l.base)
    (ht : t.IsPull) (hb : b.IsPull) (hl : l.IsPull) :
    Cx.IsCart t.rg l.rg r.rg b.rg :=
  Cx.IsCart.of_shortExact <| shortExact_rg sq e
    (TopSite.LocalSlice.dataMap _ hi ht)
    (fun y _ => TopSite.LocalSlice.dataMap _ hf hl y)
    (TopSite.LocalSlice.dataMap _ hj hb)

end CxSh.Arrow

namespace Betti

variable (A : Type) [AddCommGroup A]
variable {i : C(Z,X)} {f : C(Y,X)} {g : C(W,Z)} {j : C(W,Y)}

open CxSh.Arrow

private lemma const_square (w : ∀ x, i (g x) = f (j x)) :
    (CxSh.Arrow.const (TopSite.map g) (.id (Cx.single 0 A))).comp
      (.const (TopSite.map i) (.id (Cx.single 0 A))) =
    (CxSh.Arrow.const (TopSite.map j) (.id (Cx.single 0 A))).comp
      (.const (TopSite.map f) (.id (Cx.single 0 A))) := by
  have e : (TopSite.map i).comp (TopSite.map g) =
      (TopSite.map f).comp (TopSite.map j) := TopSite.geom_ext w
  rw [← CxSh.Arrow.const_comp, ← CxSh.Arrow.const_comp, e]

private lemma bb (S : Site) :
    (CxSh.const S (Cx.single 0 A)).BoundedBelow :=
  ⟨0, fun _ => Cx.single.isGE⟩

lemma sheafPull_proper_excision
    (e : Excises g j i f)
    (hi : IsProperMap i) (hj : IsProperMap j)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f) :
    Cx.IsCart (sheafPull A i) (sheafPull A f) (sheafPull A g) (sheafPull A j) :=
  proper_excision (const_square A e.comm) e hi hj hf hf'
    (bb ..) (bb ..) (bb ..) (bb ..)
    (fun _ => Cx.Hom.qiso_id)
    (fun _ => Cx.Hom.qiso_id)
    (fun _ _ => Cx.Hom.qiso_id)

lemma sheafPull_localHomeo_excision [TopSite.LocalSlice.{0,0}]
    (e : Excises g j i f)
    (hi : IsLocalHomeomorph i) (hj : IsLocalHomeomorph j)
    (hf : IsLocalHomeomorph f) :
    Cx.IsCart (sheafPull A i) (sheafPull A f) (sheafPull A g) (sheafPull A j) :=
  localHomeo_excision (const_square A e.comm) e hi hj hf
    (isPull_const_id _ _)
    (isPull_const_id _ _)
    (isPull_const_id _ _)

lemma pull_proper_excision
    (hx : BettiRegular X) (hz : BettiRegular Z) (hy : BettiRegular Y) (hw : BettiRegular W)
    (e : Excises g j i f)
    (hi : IsProperMap i) (hj : IsProperMap j)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f) :
    Cx.IsCart (pull A i) (pull A f) (pull A g) (pull A j) :=
  (isCart_iff_sheaf i f g j e.comm hx hz hy hw).mpr
    (sheafPull_proper_excision A e hi hj hf hf')

lemma pull_localHomeo_excision [TopSite.LocalSlice.{0,0}]
    (hx : BettiRegular X) (hz : BettiRegular Z) (hy : BettiRegular Y) (hw : BettiRegular W)
    (e : Excises g j i f)
    (hi : IsLocalHomeomorph i) (hj : IsLocalHomeomorph j)
    (hf : IsLocalHomeomorph f) :
    Cx.IsCart (pull A i) (pull A f) (pull A g) (pull A j) :=
  (isCart_iff_sheaf i f g j e.comm hx hz hy hw).mpr
    (sheafPull_localHomeo_excision A e hi hj hf)

end Betti
end

/-! ## Excision for relative points -/

section

variable {S : Scheme.{0}} {X Y Z W : SFT S}
  {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y}

lemma excises_an (s : S.pt ℂ) [IsPreimmersion i.hom] [IsPreimmersion j.hom]
    (h : ExcisionOnPoints i.hom f.hom)
    (w : g ≫ i = j ≫ f)
    (hs : f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom) :
    Excises (g.an s) (j.an s) (i.an s) (f.an s) := by
  change Excises g.pt j.pt (i.pt : Z.pt s → _) f.pt
  have hi := (i.isEmbedding_pt s).injective
  have hc (x : W.pt s) : i.pt (g.pt x) = f.pt (j.pt x) := by
    rw [← SFT.pt_comp, ← SFT.pt_comp, w]
  refine ⟨hc, hi, (j.isEmbedding_pt s).injective, ?_, ?_⟩
  · intro z y hy
    have ht : y ∈ Set.range j.pt := by
      rw [j.mem_range_analytic_pt]
      refine hs ?_
      rw [Set.mem_preimage, ← Scheme.pt.support_pt]
      exact (i.mem_range_analytic_pt (f.pt y)).mp ⟨z, hy⟩
    obtain ⟨x,rfl⟩ := ht
    exact ⟨x, hi ((hc x).trans hy.symm), rfl⟩
  · intro x hx
    have hx' : x.val ∉ Set.range i.hom.pt := by
      rintro ⟨z,hz⟩
      exact hx ⟨⟨z, by rw [← i.pt_over,hz,x.property]⟩, Subtype.ext hz⟩
    obtain ⟨y,hy,u⟩ := h x.val hx'
    exact ⟨⟨y, by rw [← f.pt_over,hy,x.property]⟩, Subtype.ext hy,
      fun z hz => Subtype.ext (u _ (congrArg Subtype.val hz))⟩

namespace Betti

variable [AnRegular] (s : S.pt ℂ) (A : Type) [AddCommGroup A]

lemma proper_excision_an [IsClosedImmersion j.hom]
    (h : IsProperExcision i.hom f.hom)
    (w : g ≫ i = j ≫ f)
    (hs : f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom) :
    Cx.IsCart (pull A (i.an s)) (pull A (f.an s)) (pull A (g.an s)) (pull A (j.an s)) := by
  have := h.closed
  have := h.proper
  exact pull_proper_excision A (X.bettiRegular s) (Z.bettiRegular s)
    (Y.bettiRegular s) (W.bettiRegular s) (excises_an s h.lifts w hs)
    (i.hom.isProperMap_an i.over) (j.hom.isProperMap_an j.over)
    (f.hom.isProperMap_an f.over) (f.hom.isSeparatedMap_an f.over)

lemma nis_excision_an [TopSite.LocalSlice.{0,0}] [IsOpenImmersion j.hom]
    (h : IsNisExcision i.hom f.hom)
    (w : g ≫ i = j ≫ f)
    (hs : f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom) :
    Cx.IsCart (pull A (i.an s)) (pull A (f.an s)) (pull A (g.an s)) (pull A (j.an s)) := by
  have := h.openImm
  have := h.etale
  exact pull_localHomeo_excision A (X.bettiRegular s) (Z.bettiRegular s)
    (Y.bettiRegular s) (W.bettiRegular s) (excises_an s h.lifts w hs)
    (i.hom.isLocalHomeomorph_an i.over)
    (j.hom.isLocalHomeomorph_an j.over)
    (f.hom.isLocalHomeomorph_an f.over)

end Betti
end

open Betti

theorem BettiExcision.assemblyStep [AnRegular] [TopSite.LocalSlice.{0,0}] :
    BettiExcision where
  proper s A _ _ _ _ _ _ _ _ _ _ := proper_excision_an s A
  excision s A _ _ _ _ _ i f g j h pb := by
    have w : g ≫ i = j ≫ f := SFT.Hom.ext pb.w
    have hs : f.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom := by
      rintro y ⟨z, hz⟩
      obtain ⟨x,-,e⟩ := Scheme.exists_preimage_of_isPullback pb z y hz
      exact ⟨x,e⟩
    rcases h with h|h
    · have := MorphismProperty.of_isPullback pb h.closed
      exact proper_excision_an s A h w hs
    · have := MorphismProperty.of_isPullback pb h.openImm
      exact nis_excision_an s A h w hs

theorem ZigComparison.assemblyStep [AnRegular] : ZigComparison where
  zigs X s _ _ _ := X.zigs (SFT.anFunctor s) _ _ (fun Y => Y.bettiRegular s)
  zig X s _ _ := (X.bettiRegular s).qiso_toMiddle
  zag X s _ _ := (X.bettiRegular s).qiso_constToMiddle

end OAI.NumberTheory.Transcendence
