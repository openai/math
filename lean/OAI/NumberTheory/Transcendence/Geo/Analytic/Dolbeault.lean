module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilteredComparison
public import OAI.NumberTheory.Transcendence.Geo.Analytic.HolChart
import OAI.NumberTheory.Transcendence.Geo.Analytic.DbarLocal

/-! # The filtered holomorphic/smooth comparison on complex manifolds

The map from the holomorphic to the smooth de Rham complex of sheaves
is a quasi-isomorphism and remains one on restricting to any filtration
step. We also characterize the image on any open.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

/-! ## Two lifting lemmas -/

universe u v

@[expose] def OntoInj {A : Cx.{u}} {B : Cx.{v}} (f : A ⟶ₖ B) (i : ℤ) : Prop :=
  Function.Surjective (f.H i) ∧ Function.Injective (f.H (i+1))

lemma ontoInj_of_decomposition {A : Cx.{u}} {B : Cx.{v}}
    (f : A ⟶ₖ B) {i : ℤ} (inj : Function.Injective (f.f (i+1)))
    (dec : ∀ (b : B.E i) (a : A.E (i+1)), B.d rfl b = f.f (i+1) a →
      ∃ (c : B.E (i-1)) (z : A.E i), f.f i z = b - B.d (sub_add_cancel i 1) c) :
    OntoInj f i := by
  constructor
  · rw [Cx.Hom.H_surj_iff]
    intro b hb
    obtain ⟨c,z,hz⟩ := dec b 0 (by rw [hb.d_zero, map_zero])
    refine ⟨z, inj ?_, -c, ?_⟩
    · rw [← f.comm, map_zero, hz, map_sub, hb.d_zero, B.d_d, sub_self]
    · rw [map_neg, hz, sub_right_comm, sub_self, zero_sub]
  · rw [Cx.Hom.H_inj_iff]
    intro a _ ha
    rw [Cx.bdry_iff rfl] at ha ⊢
    obtain ⟨b,hb⟩ := ha
    obtain ⟨c,z,hz⟩ := dec b a hb
    refine ⟨z, inj ?_⟩
    rw [← f.comm, hz, map_sub, hb, B.d_d, sub_zero]

lemma qiso_of_ontoInj {A : Cx.{u}} {B : Cx.{v}} (f : A ⟶ₖ B)
    (h : ∀ i, OntoInj f i) : f.Qiso :=
  fun i => ⟨by rw [← sub_add_cancel i 1]; exact (h (i-1)).2, (h i).1⟩

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
  {x : X} {p i : ℤ}

/-! ## Lifting a germ -/

theorem stalk_dolbeault {b : stalk x} (hb : b ∈ (stalk x).deg i)
    (hf : IsStalkFil b p) (hd : IsStalkFil ((stalk x).d b) (i+1)) :
    ∃ c ∈ (stalk x).deg (i-1), IsStalkFil c p ∧
      ∃ a ∈ (holDiffStalk x).cdga.deg i, (ofHol x).f a = b - (stalk x).d c := by
  obtain ⟨U,hx,α,ha,hfa,rfl⟩ := hf.exists_hasDeg hb
  rw [← germ_d,isStalkFil_of_germ] at hd
  obtain ⟨V,hv,le,hd⟩ := hd
  rw [← d_restr] at hd
  obtain ⟨W,le',hw,β,hfb,hb,ht⟩ := local_raise_fil (hfa.restr le) (ha.restr le) hd hv
  obtain ⟨t,d⟩ := top_fil_dbar ht (((ha.restr le).restr le').sub (by simpa using hb.d))
    (by rw [map_sub, d_d, sub_zero, d_restr]; exact hd.restr le')
  obtain ⟨a,ha,e⟩ := exists_ofHol t d hw
  rw [map_sub,germ_restr,germ_restr,germ_d] at e
  exact ⟨_, hb.germ hw, hfb.germ hw, a, ha, e⟩

/-! ## Quasi-isomorphisms -/

variable (X)

lemma shOfHol_injective (x : X) (i : ℤ) :
    Function.Injective (((shOfHol X).cxHom.app x).f i) :=
  fun _ _ h => GA.Piece.ext (ofHol_injective x (congrArg (·.val) h))

theorem shOfHol_qiso : (shOfHol X).cxHom.Qiso := by
  intro x
  change X at x
  refine qiso_of_ontoInj _ (fun i => ontoInj_of_decomposition _
    (shOfHol_injective X x _) (fun b a e => ?_))
  have hd : IsStalkFil ((stalk x).d b.val) (i+1) := by
    rw [show (stalk x).d b.val = (ofHol x).f a.val from congrArg (·.val) e]
    exact isStalkFil_ofHol a.property
  obtain ⟨c,hc,_,z,hz,eq⟩ := stalk_dolbeault b.property (isStalkFil_nonpos le_rfl _) hd
  exact ⟨⟨c,hc⟩, ⟨z,hz⟩, GA.Piece.ext eq⟩

theorem derivedOfHol_qiso : (derivedOfHol X).Qiso := by
  change (shOfHol X).cxHom.arrow.rg.Qiso
  rw [CxSh.Hom.rg_arrow]
  exact (shOfHol_qiso X).rg

theorem shOfHolFil_qiso (p : ℤ) : (shOfHolFil X p).Qiso := by
  intro x
  change X at x
  refine qiso_of_ontoInj _ (fun i => ontoInj_of_decomposition _ ?_ (fun b a e => ?_))
  · exact fun _ _ h => Subtype.ext (shOfHol_injective X x _ (congrArg (·.val) h))
  · by_cases hp : p ≤ i
    · have hd : IsStalkFil ((stalk x).d b.val.val) (i+1) := by
        rw [show (stalk x).d b.val.val = (ofHol x).f a.val.val from congrArg (·.val.val) e]
        exact isStalkFil_ofHol a.val.property
      obtain ⟨c,hc,hf,z,hz,eq⟩ := stalk_dolbeault b.val.property b.property hd
      exact ⟨⟨⟨c,hc⟩,hf⟩, ⟨⟨z,hz⟩,fun hi => (hi hp).elim⟩, Subtype.ext (GA.Piece.ext eq)⟩
    · have := shFil_isGE x i (not_le.mp hp)
      exact ⟨0, 0, Subsingleton.elim ..⟩

theorem holConst_qiso : (DiffSh.hol_over (holLog X)).constMap.single.Qiso := by
  refine (shOfHol_qiso X).cancel_left ?_
  have e : (shOfHol X).cxHom.comp (DiffSh.hol_over (holLog X)).constMap.single =
      (shConst X).single := by
    apply CxSh.Hom.arrow_injective
    rw [CxSh.Hom.comp_arrow]
    refine (shOfHol_const X).single.trans ?_
    change (shConst X).single.arrow.comp
      (CxSh.Arrow.const (.id _) (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id]
    exact CxSh.Arrow.comp_id _
  rw [e]
  exact shConst_qiso X

/-! ## Characterizing holomorphic form sections -/

variable {X} {U : Opens X}
  {s : (TopSite X).Fam (fun x => (holDiffStalk x).cdga.cx.E i) U}
  {α : Form X U}

lemma ofHol_section (h : ∀ x hx, (ofHol x).f (s x hx).val = germ hx.down α) :
    ((holDiff X).cdga.cx.sheets i).Good s ∧ α.HasType i 0 ∧ dbar α = 0 := by
  constructor
  · refine ((shOfHol X).cxHom.map i).reflect (fun x => shOfHol_injective X x i) ?_
    exact (good_germ α).congr (fun x hx => (h x hx).symm)
  · refine top_fil_dbar (isFil_iff_germ.mpr fun x hx => ?_)
      (hasDeg_of_germ fun x hx => ?_) (isFil_iff_germ.mpr fun x hx => ?_)
    · rw [← h x ⟨hx⟩]
      exact isStalkFil_ofHol (s x _).property
    · rw [← h x ⟨hx⟩]
      exact (ofHol x).map_mem (s x _).property
    · rw [germ_d, ← h x ⟨hx⟩, ← CDGA.Hom.map_d]
      exact isStalkFil_ofHol ((holDiffStalk x).cdga.d_mem (s x _).property)

theorem good_hol_iff :
    ((holDiff X).cdga.cx.sheets i).Good s ↔
      ∃ α : Form X U, ∀ x hx, (ofHol x).f (s x hx).val = germ hx.down α := by
  refine ⟨fun h => ?_, fun ⟨_,e⟩ => (ofHol_section e).1⟩
  obtain ⟨α,e⟩ := good_iff.mp ((shOfHol X).cxHom.map i h)
  exact ⟨α, fun x hx => (e x hx).symm⟩

theorem exists_ofHol_iff :
    (∃ s : (TopSite X).Fam (fun x => (holDiffStalk x).cdga.cx.E i) U,
      ∀ x hx, (ofHol x).f (s x hx).val = germ hx.down α) ↔
      α.HasType i 0 ∧ dbar α = 0 := by
  refine ⟨fun ⟨_,h⟩ => (ofHol_section h).2, fun ⟨ht,hd⟩ => ?_⟩
  choose a ha e using fun (x : X) (hx : x ∈ U) => exists_ofHol ht hd hx
  exact ⟨fun x hx => ⟨a x _, ha x hx.down⟩, fun x hx => e x hx.down⟩

variable (X) in
theorem globalOfHol_injective (i : ℤ) : Function.Injective ((globalOfHol X).f i) := by
  intro a b h
  refine CxSh.section_ext (fun x _ => GA.Piece.ext (ofHol_injective x ?_))
  exact (raw_globalOfHol a x).symm.trans (by rw [h, raw_globalOfHol]; rfl)

theorem exists_globalOfHol_iff {α : Form X} :
    (∃ s, val ((globalOfHol X).f i s) = α) ↔ α.HasType i 0 ∧ dbar α = 0 := by
  rw [← exists_ofHol_iff]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨fun x _ => ((holDiff X).cdga.cx.gEval x).f i s,
      fun x _ => (raw_globalOfHol s x).symm.trans (raw_top _ _)⟩
  · rintro ⟨s,e⟩
    refine ⟨Sheets.mkGlobal _ (fun x => s x ⟨trivial⟩)
      (fun U => ((ofHol_section e).1).res (le_top (a:=U)).hom), ?_⟩
    refine ext_germ (fun x hx => ?_)
    erw [← raw_top, raw_globalOfHol]
    exact e x ⟨hx⟩

end Form

theorem FilteredComparison.assemblyStep : FilteredComparison where
  full := Form.shOfHol_qiso
  fil := Form.shOfHolFil_qiso

end OAI.NumberTheory.Transcendence.Analytic
