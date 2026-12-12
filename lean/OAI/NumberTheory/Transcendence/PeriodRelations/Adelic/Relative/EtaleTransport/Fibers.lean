module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Comparison
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice

/-!
# A topological fiber calculation from control on singular cohomology

The hypothesis will come from solid probes: maps of singular cohomology
for preimages of sufficiently small closed coordinate discs. We need
the conclusion in sheaf cohomology for the limiting fiber.

Here we prove a germ criterion internal to sheaf cohomology, via the
simple form of Godement restriction. As the comparison on the *discs*
isn't given directly, we will sandwich between opens to feed this criterion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Function Topology Filter CxSh

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable [ls : TopSite.LocalSlice.{0,0}]

abbrev Rsec (m : ℕ) (X : Type) [TopologicalSpace X] :=
  (Coeff m (TopSite X)).Rsections

/-- Restriction to a subspace. -/
def cut (m : ℕ) (V : Set X) : Rsec m X ⟶ₖ Rsec m V :=
  (restrict m (TopSite.subtype V)).rg

lemma cut_open (m : ℕ) {V : Set X} (hv : IsOpen V) (i) :
    Surjective ((cut m V).f i) ∧
    ∀ s, (cut m V).f i s = 0 ↔
      ∀ x ∈ V, ((Coeff m (TopSite X)).god.gEval x).f i s = 0 := by
  -- Piece as in One/Refine/CoverSites
  let u := restrict m (TopSite.subtype V)
  let k := Sh.Piece.chart (f := u.base) (U := ⟨V,hv⟩) (V := Sh.const _ Unit)
    ⟨fun x _ => ⟨x.property⟩, fun _ _ _ => TopSite.over_good ..⟩
  have hk : Bijective k.total := by
    constructor
    · rintro ⟨x,_⟩ ⟨y,_⟩ e
      have : x = y := Subtype.ext (congrArg Sigma.fst e)
      subst y; rfl
    · rintro ⟨x,⟨h⟩⟩
      exact ⟨⟨⟨x,h⟩,()⟩,rfl⟩
  have b := TopSite.LocalSlice.onCochains u
    hv.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (fun _ _ => bijective_id) k hk i
  let t : ((TopSite X).yon ⟨V,hv⟩).Hom (Sh.const _ Unit) :=
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩
  let A := Coeff m (TopSite X)
  refine ⟨b.surjective.comp (A.res_god_surj t
    (by rintro _ ⟨x⟩ ⟨y⟩ _; rfl) i),fun s => ?_⟩
  change (u.onCochains k).f i ((A.god.res t).f i s) = 0 ↔ _
  rw [map_eq_zero_iff _ b.injective]
  exact ⟨fun h x hx => congrArg ((A.god.sectionEval ((TopSite X).yon ⟨V,hv⟩) x ⟨hx⟩).f i) h,
    fun h => section_ext fun x hx => h x hx.down⟩

variable (m : ℕ) (f : Geom (TopSite X) (TopSite Y))

lemma cut_preimage {U : Set Y} (hu : IsOpen U) (i : ℤ) (s : (Rsec m X).E i) :
    (cut m (f ⁻¹' U)).f i s = 0 ↔ ∀ y ∈ U, (f.toStalk (Coeff m _) y).f i s = 0 := by
  let A := Coeff m (TopSite X)
  have counit (x : X) :
      ((f.Rcounit A).app x).f i ((f.toStalk A (f x)).f i s) = (A.god.gEval x).f i s :=
    Cx.Hom.congr_f (f.Rcounit_toStalk A x) s
  rw [(cut_open m (hu.preimage f.continuous) i).2]
  refine ⟨fun h y hy => ?_,fun h x hx => ?_⟩
  · -- as in Geom.pushGEval_eq_iff
    let V : TopologicalSpace.Opens Y := ⟨U,hu⟩
    let sec : ((f.Rpush A).sheets i).Sec V :=
      Sheets.mkSec _ _ (global_gEval ((f.globalToPush A.god).f i s) V)
    have e : sec = 0 := ((f.isPush_counit (A.god.sheets i)).bijective_topSec V).injective (by
      ext x hx
      exact ((counit x).trans (h x hx.down)).trans
        (map_zero (((f.Rcounit A).app x).f i)).symm)
    exact congrArg (fun z => z.app y ⟨hy⟩) e
  · specialize h (f x) hx
    exact (counit x).symm.trans
      ((congrArg _ h).trans (map_zero (((f.Rcounit A).app x).f i)))

lemma germ_kernel (y : Y) (i : ℤ) (s : (Rsec m X).E i) :
    (f.toStalk (Coeff m _) y).f i s = 0 ↔
      ∃ U, IsOpen U ∧ y ∈ U ∧ (cut m (f ⁻¹' U)).f i s = 0 := by
  refine ⟨fun h => ?_,fun ⟨_,hu,hy,e⟩ => (cut_preimage m f hu i s).mp e y hy⟩
  have ev := ((global_gEval ((f.globalToPush (Coeff m _).god).f i s)).regAt y).eventuallyEq
    ((Sheets.global_zero _).regAt y) h
  obtain ⟨U,hU,hu,hy⟩ := mem_nhds_iff.mp ev
  exact ⟨_,hu,hy,(cut_preimage m f hu i s).mpr (fun _ hz => hU hz)⟩

lemma germ_factor {y} {V} (hv : V ∈ comap f (𝓝 y)) (ho : IsOpen V) :
    ∃ e : _ ⟶ₖ _, e.comp (cut m V) = f.toStalk (Coeff m _) y := by
  refine Cx.Hom.exists_factor (fun i => (cut_open m ho i).1) ?_
  intro i a b h
  obtain ⟨_,hb,hsub⟩ := hv
  obtain ⟨U,hU,hu,hy⟩ := mem_nhds_iff.mp hb
  rw [← sub_eq_zero,← map_sub] at h ⊢
  exact (germ_kernel ..).mpr ⟨_,hu,hy,
    ((cut_open m (hu.preimage f.continuous) i).2 _).mpr
      (fun x hx => ((cut_open m ho i).2 _).mp h x (hsub (hU hx)))⟩

def step {U V : Set X} (h : V ⊆ U) : Rsec m U ⟶ₖ Rsec m V :=
  (restrict m (TopSite.map ⟨_,continuous_inclusion h⟩)).rg

omit ls in
lemma restrict_rg_comp {Z : Type} [TopologicalSpace Z]
    (g : Geom (TopSite Y) (TopSite Z)) (a : Geom (TopSite X) (TopSite Z))
    (h : ∀ x, g (f x) = a x) :
    (restrict m f).rg.comp (restrict m g).rg = (restrict m a).rg := by
  obtain rfl : a = g.comp f := (TopSite.geom_ext h).symm
  exact (Arrow.rg_comp _ _).symm

omit ls in
lemma step_cut {U V : Set X} (h : V ⊆ U) :
    (step m h).comp (cut m U) = cut m V :=
  restrict_rg_comp _ _ _ _ (fun _ => rfl)

structure Test (l : Filter X) (F : Set X) : Prop where
  surj (i : ℤ) :
    ∃ U ∈ l, ∃ h : F ⊆ U, IsOpen U ∧ Surjective ((step m h).H i)
  inj (i : ℤ) : ∀ U ∈ l, ∀ (h : F ⊆ U), IsOpen U →
    ∀ a, (step m h).H i a = 0 → ∃ V ∈ l, ∃ h' : V ⊆ U, IsOpen V ∧ (step m h').H i a = 0

variable {m f}

omit ls in
lemma across {A B C : Cx} (u : A ⟶ₖ B) (v : B ⟶ₖ C) (w : A ⟶ₖ C)
    (h : v.comp u = w) (i : ℤ) (a) :
    v.H i (u.H i a) = w.H i a := by
  rw [← h,Cx.Hom.comp_H]
  rfl

lemma cut_epi {U : Set X} (ho : IsOpen U) {B : Cx} {u v : Rsec m U ⟶ₖ B}
    (h : u.comp (cut m U) = v.comp (cut m U)) : u = v :=
  Cx.Hom.ext fun i x => by
    obtain ⟨a,rfl⟩ := (cut_open m ho i).1 x
    exact Cx.Hom.congr_f h a

lemma Test.germ {y : Y}
    (h : Test m (comap f (𝓝 y)) (f ⁻¹' {y})) :
    ∃ r : _ ⟶ₖ _, r.comp (f.toStalk (Coeff m _) y) = cut m (f ⁻¹' {y}) ∧ r.Qiso := by
  let s := f.toStalk (Coeff m _) y
  let F := f ⁻¹' {y}
  have eq (i) (a b) (e : s.f i a = s.f i b) :
      (cut m F).f i a = (cut m F).f i b := by
    rw [← sub_eq_zero,← map_sub] at e ⊢
    obtain ⟨U,_,hy,hu⟩ := (germ_kernel m f y ..).mp e
    have := Cx.Hom.congr_f (step_cut m (Set.preimage_mono (f := f)
      (Set.singleton_subset_iff.mpr hy))) (a-b)
    rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,hu,map_zero] at this
    exact this.symm
  obtain ⟨r,hr⟩ := Cx.Hom.exists_factor (f.toStalk_surjective_top _ y) eq
  have sq (U : Set X) (ho : IsOpen U) (hU : F ⊆ U) (g : _ ⟶ₖ _)
      (e : g.comp (cut m U) = s) :
      r.comp g = step m hU := by
    apply cut_epi ho
    rw [Cx.Hom.comp_assoc,e,step_cut]
    exact hr
  refine ⟨r,hr,fun i => ⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z,hz,hza⟩ := Cx.cl_surj a
    obtain ⟨b,rfl⟩ := f.toStalk_surjective_top _ y i z
    obtain ⟨U,ho,hy,hb⟩ := (germ_kernel m f y _ ((Rsec m X).d rfl b)).mp
      (by rw [← Cx.Hom.comm]; exact hz)
    rw [← Cx.Hom.comm] at hb
    let V := f ⁻¹' U
    have hV : F ⊆ V := Set.preimage_mono (Set.singleton_subset_iff.mpr hy)
    have hvo : IsOpen V := ho.preimage f.continuous
    have hv : V ∈ comap f (𝓝 y) := preimage_mem_comap (ho.mem_nhds hy)
    obtain ⟨g,e⟩ := germ_factor m f hv hvo
    let c := (Rsec m V).cl ((cut m V).f i b)
    have hc : g.H i c = a := by
      rw [show g.H i c = _ from g.H_cl hb]
      rw [show g.f i ((cut m V).f i b) = _ from Cx.Hom.congr_f e b]
      exact hza
    obtain ⟨W,hw,hW,hwo,h0⟩ := h.inj i _ hv hV hvo c
      (by rw [← across _ _ _ (sq _ hvo hV g e),hc,ha])
    obtain ⟨g',e'⟩ := germ_factor m f hw hwo
    have eg : g'.comp (step m hW) = g := by
      apply cut_epi hvo
      rw [Cx.Hom.comp_assoc,step_cut,e',e]
    rw [← hc, ← across _ _ _ eg,h0,map_zero]
  · intro a
    obtain ⟨U,hu,hU,ho,hj⟩ := h.surj i
    obtain ⟨g,e⟩ := germ_factor m f hu ho
    obtain ⟨c,rfl⟩ := hj a
    exact ⟨_,across _ _ _ (sq _ ho hU g e) i c⟩

lemma Test.fibered {y : Y}
    (h : Test m (comap f (𝓝 y)) (f ⁻¹' {y})) :
    Fibered m f y := by
  intro X' Y' _ _ _ j g i sq p e
  subst y
  obtain ⟨r,hr,hq⟩ := h.germ
  let F := f ⁻¹' {i p}
  have mem (x : X') : j x ∈ F :=
    (sq.comm x).trans (congrArg i (Subsingleton.elim (α := Y') _ _))
  let u := TopSite.map (⟨_,j.continuous.subtype_mk mem⟩ : C(X',F))
  have hi : IsEmbedding (i : Y' → Y) := by
    exact IsEmbedding.of_subsingleton _
  have hu : IsHomeomorph u := by
    rw [isHomeomorph_iff_isEmbedding_surjective]
    refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).mp (sq.isEmbedding_f hi), ?_⟩
    intro x
    obtain ⟨z,hz,_⟩ := sq.lift x.val p x.property
    exact ⟨z,Subtype.ext hz⟩
  have cut_eq : (restrict m u).rg.comp (cut m F) = (restrict m j).rg :=
    restrict_rg_comp _ _ _ _ (fun _ => rfl)
  have e : (bc m sq.geom_comm).app p =
      (g.toStalk _ p).comp ((restrict m u).rg.comp r) := by
    have he := (restrict m j).toStalk sq.geom_comm p
    rw [← cut_eq, ← hr, ← Cx.Hom.comp_assoc _ r, ← Cx.Hom.comp_assoc] at he
    exact Cx.Hom.ext fun k x => by
      obtain ⟨a,rfl⟩ := f.toStalk_surjective_top _ (i p) k x
      exact Cx.Hom.congr_f he a
  rw [Sound,e]
  exact (g.toStalk_qiso _ (TopSite.isCenter_subsingleton p)).comp
    ((restrict_homeo _ hu m).comp hq)

lemma Test.around {y : Y}
    (h : Test m (comap f (𝓝 y)) (f ⁻¹' {y})) :
    Around m f y := by
  intro P _ j hj
  apply Test.fibered
  change Test m (comap (j ∘ f) (𝓝 (j y))) (f ⁻¹' (j ⁻¹' {j y}))
  rwa [← comap_comap, ← hj.isInducing.nhds_eq_comap, show j ⁻¹' {j y} = {y} from Set.ext fun _ => hj.injective.eq_iff]

open Betti

omit ls

abbrev incl {U V : Set X} (h : V ⊆ U) : C(V,U) :=
  ⟨_,continuous_inclusion h⟩

abbrev betStep (m : ℕ) {U V : Set X} (h : V ⊆ U) :=
  pull (ZMod m) (incl h)

lemma zig_step {U V : Set X} (hu : BettiRegular U) (hv : BettiRegular V)
    (h : V ⊆ U) (i : ℤ) (a : (Rsec m U).H i) :
    shBet (ZMod m) V i ((step m h).H i a) =
      (betStep m h).H i (shBet _ U i a) :=
  (hv.shBet_eq ..).mpr ((hu.zig_shBet a).pull (incl h))

lemma betStep_comp {U V W : Set X} (h : V ⊆ U) (k : W ⊆ V) (i : ℤ)
    (a : cohom (ZMod m) U i) :
    (betStep m k).H i ((betStep m h).H i a) = (betStep m (k.trans h)).H i a :=
  across _ _ _ (Betti.pull_comp ..).symm _ _

/-- It suffices to know singular-cohomology invariance on a basis
of neighborhoods — even thickness by closed discs. -/
lemma test_of_betti {y : Y}
    (hx : BettiRegular X) (hf : BettiRegular (f ⁻¹' {y}))
    (h : ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧
      ∃ e : f ⁻¹' {y} ⊆ f ⁻¹' V, (betStep m e).Qiso) :
    Test m (comap f (𝓝 y)) (f ⁻¹' {y}) := by
  constructor
  · intro i
    obtain ⟨V,hV,_,e,he⟩ := h _ univ_mem
    obtain ⟨W,hW,ho,hy⟩ := mem_nhds_iff.mp hV
    let S := f ⁻¹' W
    have k : f ⁻¹' {y} ⊆ S := Set.preimage_mono (Set.singleton_subset_iff.mpr hy)
    have l : S ⊆ f ⁻¹' V := Set.preimage_mono hW
    have hs := hx.isOpen (ho.preimage f.continuous)
    refine ⟨S,preimage_mem_comap (ho.mem_nhds hy),k,ho.preimage f.continuous,fun a => ?_⟩
    obtain ⟨b,hb⟩ := (he i).surjective (shBet _ _ i a)
    obtain ⟨c,hc⟩ := hs.bijective_shBet.surjective ((betStep m l).H i b)
    refine ⟨c,hf.bijective_shBet.injective ?_⟩
    rw [zig_step hs hf, hc, betStep_comp, hb]
  · rintro i R ⟨U,hU,u⟩ r hr a ha
    obtain ⟨V,hV,v,e,he⟩ := h U hU
    obtain ⟨W,hW,ho,hy⟩ := mem_nhds_iff.mp hV
    let S := f ⁻¹' W
    have l : S ⊆ f ⁻¹' V := Set.preimage_mono hW
    have j : f ⁻¹' V ⊆ R := (Set.preimage_mono v).trans u
    have hs := hx.isOpen (ho.preimage f.continuous)
    refine ⟨S,preimage_mem_comap (ho.mem_nhds hy),l.trans j,
      ho.preimage f.continuous,hs.bijective_shBet.injective ?_⟩
    have h0 : (betStep m j).H i (shBet _ R i a) = 0 := by
      apply (he i).injective
      rw [map_zero,betStep_comp, ← zig_step (hx.isOpen hr) hf r, ha,map_zero]
    rw [zig_step (hx.isOpen hr) hs,map_zero, ← betStep_comp j l,h0,map_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
