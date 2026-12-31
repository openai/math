module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-! # Transport on dense subquivers -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG _root_.CategoryTheory Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {C D : DGCat.{0}} [Stable C] [Stable D] {M : Metal}
variable {L : Lab ι} {s : Lab.Stencil σ ι}

section
variable [PricingAPI]

/-- An everywhere complete target price family for light comparisons. -/
theorem lamp_prices (c : s.Covers L) (m : M.Good) (d : σ → ℕ) :
    ∃ q : (ι → ℂ) → Price (M.probe d).triCat, (∀ z, (q z).Complete) ∧
      ∀ {C : DGCat.{0}} [Stable C] {j : Light C M d} {p r},
        Light.Shines j L s p r → ∀ ⦃z⦄, z ∈ L.tube → j.Shows (p z) (q z) r := by
  have h (z : ι → ℂ) :
      ∃ t, z ∈ L.tube → t ∈ (Lab.orthant σ).tube ∧ s.route t = z := by
    by_cases hz : z ∈ L.tube
    · obtain ⟨t,a,b⟩ := c hz
      exact ⟨t,fun _ => ⟨a,b⟩⟩
    · exact ⟨0, fun he => (hz he).elim⟩
  choose t ht using h
  refine ⟨fun z => M.tariff m d (t z), fun z =>
    Probe.complete d ⟨M.price,m.complete⟩ (t z), ?_⟩
  intro C _ j p r v z hz
  obtain ⟨a,b⟩ := ht z hz
  have e := (v a (b.symm ▸ hz)).shows m
  rw [b] at e
  exact e

end

namespace Scene
variable {A : Scene L} {m : Seal.Mode} {G : Graph}
variable {f : G.Map A.seed}
  {p : (ι → ℂ) → Price D.triCat} {g : G.Rep D.Obj} {a r : ℝ}

theorem Part.post {F} (h : A.Part m f p g r F)
    {q : (ι → ℂ) → Price C.triCat} {d : D ⟶ C}
    (k : ∀ ⦃z⦄, z ∈ L.tube → d.Shows (p z) (q z) a) :
    A.Part m f q (g.post d.h) (r * a) (F ≫ d) :=
  ⟨fun _ hz => (h.1 hz).trans (k hz),
    ⟨Graph.Rep.postIso _ (DMap.hComp F d) ≪≫ Graph.Rep.isoPost h.2.some d.h⟩⟩

namespace Dense
variable [SealLaw] (w : A.Dense m f) (h : A.Ready)
  (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
include w h hp

theorem lift {q : (ι → ℂ) → Price C.triCat} {d : D ⟶ C}
    (hq : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (q z))
    (k : ∀ ⦃z⦄, z ∈ L.tube → d.Shows (p z) (q z) a)
    {K} (x : A.Part m f q (g.post d.h) (r*a) K) :
    A.Part m f p g r (A.part m f p g) ∧ A.part m f p g ≫ d = K := by
  have y := w.part h hp ((h.pre f).lift hp hq k (x.crop h)).1
  exact ⟨y,w.unique h hq (y.post k) x⟩

/-- Two beams matching the same positive data, one for the source (on the small
seed), one for the proposed target, certify the gate. -/
theorem beam [PricingAPI] [PrismLaw]
    (c : s.Covers L) (m' : M.Good) {R : Roll G (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R)
    (x : ProbeBeam L s R (A.sec m).P.price ((A.gen m).pre f) (r * a))
    (y : ProbeBeam L s R p g a) :
    A.Part m f p g r (A.part m f p g) := by
  obtain ⟨q,hq,l⟩ := lamp_prices c m' d
  obtain ⟨j,v,t⟩ := x
  obtain ⟨k,v',t'⟩ := y
  exact (w.lift h hp (fun z _ => m.complete (hq z)) (l v')
    ⟨l v, (PrismLaw.clean d m').unique u t t'⟩).1


end Dense
end Scene

namespace Across
variable {G : Graph}
  {B C D : Type} [Category B] [Category C] [Category D]

def Extends (x : G.Rep C) (F H : C ⥤ D) : Prop :=
  ∀ i : x.post F ≅ x.post H, ∃ j : F ≅ H, ∀ v, j.hom.app (x.obj v) = i.hom.app v

variable {x y : G.Rep C} {F H F' H' : C ⥤ D}

lemma iso (h : Extends x F H) (p : x ≅ y) : Extends y F H := by
  intro i
  obtain ⟨j,t⟩ := h ((Graph.Rep.isoPost p F) ≪≫ i ≪≫ (Graph.Rep.isoPost p H).symm)
  refine ⟨j, fun v => ?_⟩
  let e := Graph.Rep.isoAt p v
  rw [← cancel_epi (F.map e.hom), j.hom.naturality, t]
  change (F.map e.hom ≫ _ ≫ H.map e.inv) ≫ _ = _
  simp only [Category.assoc, ← H.map_comp, Iso.inv_hom_id, H.map_id, Category.comp_id]

lemma post (h : Extends x F H) (f : F ≅ F') (g : H ≅ H') : Extends x F' H' := by
  intro i
  obtain ⟨j,t⟩ := h (x.postIso f ≪≫ i ≪≫ (x.postIso g).symm)
  refine ⟨f.symm ≪≫ j ≪≫ g, fun v => ?_⟩
  change f.inv.app _ ≫ j.hom.app _ ≫ g.hom.app _ = _
  rw [t]
  change _ ≫ (f.hom.app _ ≫ i.hom.app _ ≫ g.inv.app _) ≫ _ = _
  simp

lemma change {e : B ⥤ C} [e.IsEquivalence] {x : G.Rep B}
    (h : Extends x (e ⋙ F) (e ⋙ H)) : Extends (x.post e) F H := by
  intro i
  obtain ⟨j,t⟩ := h i
  let W := (Functor.whiskeringLeft B C D).obj e
  refine ⟨W.preimageIso j, fun v => ?_⟩
  change (W.map (W.preimageIso j).hom).app _ = _
  have h0 : W.map (W.preimageIso j).hom = j.hom := W.map_preimage _
  rw [h0]
  exact t v

lemma into {k : B ⥤ D} {p : C ⥤ B}
    (h : Extends x F (p ⋙ k)) {y} (i : x.post p ≅ y)
    (j : x.post F ≅ y.post k) :
    ∃ e : F ≅ p ⋙ k, ∀ v,
      e.hom.app (x.obj v) ≫ k.map (i.hom.app v) = j.hom.app v := by
  let u : x.post (p ⋙ k) ≅ y.post k := Graph.Rep.isoPost i k
  obtain ⟨e,he⟩ := h (j ≪≫ u.symm)
  refine ⟨e, fun v => ?_⟩
  rw [he]
  exact (Graph.Rep.comp_app (j ≪≫ u.symm).hom u.hom v).symm.trans
    (by rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id])

end Across

namespace Scene
variable {A : Scene L} {m : Seal.Mode} {G : Graph} [SealLaw]
  {f : G.Map A.seed} {p : (ι → ℂ) → Price D.triCat} {a b : ℝ}

theorem Dense.iso_small (w : A.Dense m f) (h : A.Ready)
    (hp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {F F' : (A.sec m).C ⟶ D} (u : A.Runs m p a F) (v : A.Runs m p b F')
    (i : ((A.gen m).pre f).post F.h ≅ ((A.gen m).pre f).post F'.h) :
    ∃ j : F.h ≅ F'.h, ∀ k,
      j.hom.app ((A.gen m).obj (f.obj k)) = i.hom.app k := by
  have := w.iso
  refine Across.iso (Across.change (Across.post ?_
    (DMap.hComp _ F) (DMap.hComp _ F'))) (h.crop m f).gen.some i
  intro t
  obtain ⟨j,e⟩ := (h.pre f).iso hp ((h.crop m f).post u).runs ((h.crop m f).post v).runs t
  exact ⟨isoH j,e⟩


variable [PricingAPI] [PrismLaw]

-- Avoid expensive defeq through composites/DG projections here.
set_option backward.isDefEq.lazyProjDelta false in
/-- Every detector comparison on a small seed extends, so live agreement
can force *all* exponents. The chosen coordinate change `i` on that seed
is retained. -/
theorem Dense.force (w : A.Dense m f) (h : A.Ready)
    (c : s.Covers L) (m' : M.Good) {R : Roll G (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R)
    {j : Light (A.sec m).C M d} (v : Light.Shines j L s (A.sec m).P.price a)
    (x : R.Frame ((((A.gen m).pre f).post j.h).post (M.portrait d).view))
    {k : Light D M d} (v' : Light.Shines k L s p b)
    {g : G.Rep D.Obj} (y : R.Frame ((g.post k.h).post (M.portrait d).view))
    {r} {F : (A.sec m).C ⟶ D} (t : A.Runs m p r F)
    (i : ((A.gen m).pre f).post F.h ≅ g) :
    ∃ e : j.h ≅ F.h ⋙ k.h, ∀ z l (hl : R.live z l),
      ((M.portrait d).view.map
        (e.hom.app ((A.gen m).obj (f.obj z)) ≫ k.h.map (i.hom.app z))).app l ≫
        ((y.vertex z).iso l hl).hom = ((x.vertex z).iso l hl).hom := by
  obtain ⟨q,hq,tq⟩ := lamp_prices c m' d
  obtain ⟨mch,t'⟩ := (PrismLaw.clean d m').agree u x y
  have ex : Across.Extends ((A.gen m).pre f) j.h (F.h ⋙ k.h) :=
    Across.post (w.iso_small h (fun z _ => m.complete (hq z)) (tq v)
      (fun _ hz => (t hz).trans (tq v' hz))) (Iso.refl _) (DMap.hComp F k)
  obtain ⟨e,he⟩ := Across.into ex i mch
  refine ⟨e,fun z l hl => ?_⟩
  rw [show e.hom.app ((A.gen m).obj (f.obj z)) ≫ k.h.map (i.hom.app z)
    = mch.hom.app z from he z]
  exact t' z l hl


omit [SealLaw] in
theorem tiny_beam
    (c : s.Covers L) (m' : M.Good) {R : Roll A.seed (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R)
    (x : ProbeBeam L s R (A.sec m).P.price (A.gen m) a) :
    A.Tiny m := by
  intro J _ v _ ε
  obtain ⟨_,p,q⟩ := x
  exact p.tiny m' c _ (fun j => (PrismLaw.clean d m').lit u (q.some.vertex (v j))) ε

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
