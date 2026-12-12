module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeDbar
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilComparison
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-! # Acyclicity of the holomorphic structure sheaf and forms

Via ∂̄-acyclicity: the inclusion of F^(p+1) into F^p on global smooth forms
induces a surjection on cohomology in degrees above p, and a bijection above p+1.
Via filtered comparison this shows derived sections of the graded piece
(holomorphic p-forms in degree p) moreover vanish above p.

Applies on any single chart with a Runge exhaustion.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Form TopologicalSpace

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

section
variable {A B C D : Cx.{0}} {i : ℤ}

private lemma OntoInj.vanish {f : A ⟶ₖ B} {g : B ⟶ₖ C}
    (hf : OntoInj f i) (h : Cx.ShortExact f g) : Subsingleton (C.H i) :=
  Cx.zero_of_exact_surj_inj (h.les.mid i) (h.les.right rfl) (h.les.left rfl) hf.1 hf.2

open Function in
private lemma ontoInj_iff {f : A ⟶ₖ B} {g : C ⟶ₖ D} {a : A ⟶ₖ C} {b : B ⟶ₖ D}
    (ha : a.Qiso) (hb : b.Qiso) (h : b.comp f = g.comp a) :
    OntoInj f i ↔ OntoInj g i := by
  calc
    _ ↔ OntoInj (b.comp f) i := by
      symm
      rw [OntoInj, Cx.Hom.comp_H, Cx.Hom.comp_H]
      exact and_congr (Surjective.of_comp_iff' (hb i) (f.H i))
        (Injective.of_comp_iff (hb _).injective (f.H _))
    _ ↔ _ := by
      rw [h, OntoInj, Cx.Hom.comp_H, Cx.Hom.comp_H]
      exact and_congr (Surjective.of_comp_iff (g.H i) (ha i).surjective)
        (Injective.of_comp_iff' (g.H _) (ha _))

end

namespace DolbeaultAcyclic

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
  (h : DolbeaultAcyclic X) {p i : ℤ}
include h

private lemma smooth (hi : p < i) :
    OntoInj (Cx.Subcomplex.inclusion (cxFil_mono (X:=X) (U:=⊤) (show p ≤ p+1 by omega))) i := by
  refine ontoInj_of_decomposition _
    (fun _ _ e => Subtype.ext (congrArg (·.val) e)) (fun b a e => ?_)
  have hb : (val b.val).IsFil p := b.property
  have hd : (d (val b.val)).IsFil (p+1) := by
    rw [show d (val b.val) = val a.val from congrArg (fun x => val x.val) e]
    exact a.property
  have hbar : dbar (hproj p (val b.val)) = 0 := by
    rw [← hb.hproj_d]
    exact hd.hproj_eq_zero (by omega)
  obtain ⟨β,hβ,hbe⟩ := h ((hasDeg_val _).type_hproj p) hbar (by omega)
  have hb' : β.HasDeg (i-1) := by convert hβ.deg using 1; omega
  exact ⟨⟨⟨β,hb'⟩,hβ.isFil⟩,
    ⟨b.val - (cx X).d (sub_add_cancel i 1) ⟨β,hb'⟩, raise_fil hb hβ hbe⟩, Subtype.ext rfl⟩

variable [MetrizableSpace X]

private lemma smoothSh (hi : p < i) :
    OntoInj (CxSh.Subcomplex.inclusion (shFil_mono (X:=X) (show p ≤ p+1 by omega))).rg i := by
  refine (ontoInj_iff (intoFil_qiso X _) (intoFil_qiso X _) ?_).mp (h.smooth hi)
  unfold intoFil
  rw [← Cx.Hom.comp_assoc (CxSh.Hom.rg _), ← CxSh.Hom.intoRsections,
    Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
  rfl

private lemma holSh (hi : p < i) :
    OntoInj (CxSh.Subcomplex.inclusion (CxSh.cut.antitone (X:=(holDiff X).cdga.cx)
      (show p ≤ p+1 by omega))).rg i := by
  refine (ontoInj_iff (shOfHolFil_qiso X _).rg
    (shOfHolFil_qiso X _).rg ?_).mpr (h.smoothSh hi)
  rw [← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]
  rfl

theorem term (p : ℤ) : ((holDiff X).cdga.cx.term p).Acyclic := by
  intro i hi
  have := (h.holSh (show p < i+p by omega)).vanish (CxSh.cut.shortExact _ rfl).rg
  exact (((holDiff X).cdga.cx.term p).shiftEquiv (i:=i) (m:=p) rfl).surjective.subsingleton

theorem holSheaf : (HolSheaf X).toAbSh.Acyclic := by
  intro i hi
  have : Subsingleton ((holDiff X).cdga.deg0.toAbSh.H i) := h.term 0 i hi
  let b := (holDiff X).base
  exact (b.toHom.toAbSh.bijective_H (fun x => (b x).bijective) i).injective.subsingleton

end DolbeaultAcyclic

namespace HolSheaf

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]

-- As in Geo.An.StalkSmooth (special case here avoids importing AG).
private lemma bij_pull (e : Chart X Y) {x : X} (hx : x ∈ e.source) :
    Function.Bijective (HolOs.pull e (e.regAt hx)) := by
  constructor
  · intro a b h
    apply HolOs.ext_rep
    rw [← e.map_nhds_eq hx]
    exact (HolOs.rep_pull e (e.regAt hx) a).symm.trans (h.symm ▸ HolOs.rep_pull e (e.regAt hx) b)
  · intro a
    have h : HolAt a.rep (e.symm (e x)) := by rw [e.left_inv hx]; exact a.holAt_rep
    refine ⟨holGerm _ (a.rep ∘ e.symm), ?_⟩
    rw [HolOs.pull_holGerm _ _ (h.comp (e.symm_regAt (e.map_source hx)))]
    exact (holGerm_congr ((e.eventually_left_inv hx).mono fun _ hy => congrArg a.rep hy)).trans a.holGerm_rep

lemma acyclicOn_iff (U : Opens X) :
    (HolSheaf X).toAbSh.AcyclicOn ((TopSite X).yon U) ↔ (HolSheaf U).toAbSh.Acyclic := by
  let f : C(U,X) := ⟨_,continuous_subtype_val⟩
  let m := map f (fun _ => regAt_subtype_val)
  let a : (HolSheaf X).toAbSh.Arrow (HolSheaf U).toAbSh :=
    ⟨TopSite.map f, fun x => (m x).toAddMonoidHom,m.good⟩
  refine a.acyclicOn_iff_open U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun x => ?_)
  change U at x
  let e : Chart U X := Chart.subtype (U : Set X) ⟨_,x.2⟩
  exact bij_pull (x:=x) e (mem_interior_iff_mem_nhds.mpr (U.isOpen.mem_nhds x.2))

variable {ι : Type} [Fintype ι]

theorem acyclic_runge (e : Chart X (ι → ℂ)) (he : e.source = univ)
    (r : RungeExhaustion e.target) :
    (HolSheaf X).toAbSh.Acyclic := by
  have : CManifold X :=
    ⟨fun x => ⟨_, (e.hasDim_iff (he.symm.subset (mem_univ x))).mp (hasDim_cdim _)⟩⟩
  have := (e.toOpenPartialHomeomorph.isOpenEmbedding he).isEmbedding.metrizableSpace
  exact (dolbeaultAcyclic_of_runge e he r).holSheaf

theorem acyclicOn_runge (e : Chart X (ι → ℂ)) (r : RungeExhaustion e.target) :
    (HolSheaf X).toAbSh.AcyclicOn ((TopSite X).yon e.openSource) := by
  rw [acyclicOn_iff]
  change (HolSheaf e.source).toAbSh.Acyclic
  cases isEmpty_or_nonempty e.source with
  | inl hempty =>
    let : CManifold e.source := ⟨isEmptyElim⟩
    have := e.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.metrizableSpace
    exact DolbeaultAcyclic.holSheaf (fun _ _ _ _ _ _ =>
      ⟨0, hasType_zero .., ext_of_eqAt isEmptyElim⟩)
  | inr h =>
    let c := (Chart.subtype _ (Set.nonempty_coe_sort.mp h)).trans e
    have ht : c.target = e.target := by
      simp only [c, RegChart.trans_target, Chart.subtype_target, e.open_source.interior_eq]
      exact inter_eq_self_of_subset_left (fun _ => e.map_target)
    apply acyclic_runge c _ (by rw [ht]; exact r)
    simp [c,e.open_source.interior_eq]

end HolSheaf

theorem RungeVanishing.assemblyStep : RungeVanishing where
  acyclic := HolSheaf.acyclic_runge
  acyclicOn := HolSheaf.acyclicOn_runge

end OAI.NumberTheory.Transcendence.Analytic
