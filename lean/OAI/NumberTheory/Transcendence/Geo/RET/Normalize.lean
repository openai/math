module

public import OAI.NumberTheory.Transcendence.Geo.RET.Normal
public import OAI.NumberTheory.Transcendence.Geo.RET.Removal
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Normalizing a holomorphic image

Here we combine normalization, spreading and removability to factor a
holomorphic map into a variety through a normal variety. We then prove
`NormalizeImage` and give the main criterion to be used in
`FiniteRET`.
-/

open AlgebraicGeometry CategoryTheory Filter Set Topology

namespace AlgebraicGeometry.Scheme

/-! ### Spreading a residue-field-valued point -/

universe u

variable {X Z Y : Scheme.{u}}

open IdealSheafData TopologicalSpace

private theorem closed_model (z : Z) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (i : W ⟶ Z),
      IsClosedImmersion i ∧ i (genericPoint W) = z := by
  let I := vanishingIdeal (Closeds.closure {z})
  refine ⟨_, inferInstance, I.subschemeι, inferInstance, ?_⟩
  apply ((genericPoint_spec _).image I.subschemeι.continuous).eq
  rw [image_univ, range_subschemeι, coe_support_vanishingIdeal]
  exact closure_closure.symm

/-- Spread a residue-field-valued point along an immersion containing
the given source point. -/
public theorem spread_residue (t : Z ⟶ X) (p : Y ⟶ X) [LocallyOfFiniteType p]
    (z : Z) (y : Y.pt (Z.residueField z))
    (hy : p.pt y = t.pt (Z.ptRes z)) :
    ∃ (W : Scheme.{u}) (i : W ⟶ Z) (g : W ⟶ Y) (w : W.pt (Z.residueField z)),
      IsImmersion i ∧ g ≫ p = i ≫ t ∧ i.pt w = Z.ptRes z ∧ g.pt w = y := by
  obtain ⟨W, _, i, _, he⟩ := closed_model z
  let η := genericPoint W
  let : Field (W.Os η) := (show IsField (W.Os η) from Field.toIsField W.functionField).toField
  have e : (i.pt (W.ptOs η)).support = z := by rw [pt.support_pt, pt.support_ptOs]; exact he
  let j := (i.pt (W.ptOs η)).evalRes' z e
  have hj : (Z.ptRes z).map j = i.pt (W.ptOs η) := pt.ptRes_map_evalRes' ..
  have hy' : p.pt (y.map j) = (i ≫ t).pt (W.ptOs η) := by
    rw [pt.pt_map, hy, ← pt.pt_map, hj, pt.pt_comp]
  obtain ⟨U, hU, g, hgη, hg⟩ := spread_out_of_isGermInjective' (i ≫ t) p
    (x := η) (y.map j).hom (congrArg pt.hom hy')
  have hη : (Z.ptRes z).support = (U.ι ≫ i) ⟨η, hU⟩ :=
    (pt.support_ptRes _).trans he.symm
  obtain ⟨w, -, hw⟩ := pt.exists_of_surjective_mapRes _
    ((U.ι ≫ i).bijective_mapRes _).surjective hη
  refine ⟨_, _, g, w, ?_, ?_, hw, ?_⟩
  · infer_instance
  · rw [hg, Category.assoc]
  let wη : U.toScheme.pt (W.Os η) := ⟨U.fromSpecStalkOfMem η hU⟩
  have eq : w.map j = wη := by
    apply (U.ι ≫ i).pt_injective
    have : U.ι.pt wη = W.ptOs η := pt.ext (U.fromSpecStalkOfMem_ι ..)
    rw [pt.pt_map, hw, hj, pt.pt_comp, this]
  apply pt.map_field_injective j
  change (g.pt w).map j = _
  rw [← pt.pt_map, eq]
  exact pt.ext hgη.symm

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Type} [Field k] {X Y Z : SFT (Sp k)} {s : (Sp k).pt ℂ}
variable {M : Type*} [TopologicalSpace M] [Plots M] [CManifold M] [Nonempty M]

open AlgebraicGeometry.Scheme

/-! ### The factorization through a normal variety

A more basic lifting lemma: layouts are Z → X ← Y and l : M → Z(ℂ).
A lift of the reference point (generic for l) over κ(z) determines a
lift of l on some large open set by spreading. If Y → X is finite then
this extends throughout M.
-/

private theorem lift_of_residue
    (t : Z ⟶ X) (p : Y ⟶ X) [IsFinite p.hom]
    (l : M → Z.pt s) (hl : ∀ m, HolAt l m)
    (z : Z.X) (hz : ∀ m, (l m).1.support ≤ z)
    (hd : ∀ U, IsOpen U → z ∈ U → Dense {m | (l m).1.support ∈ U})
    (y : Y.X.pt (Z.X.residueField z))
    (hy : p.hom.pt y = t.hom.pt (Z.X.ptRes z)) :
    ∃ g : M → Y.pt s,
      (∀ m, HolAt g m) ∧ p.pt ∘ g = t.pt ∘ l ∧
      y.support ∈ closure (range (fun m => (g m).1.support)) ∧
      (∀ α : M → M, Continuous α → l ∘ α = l → g ∘ α = g) ∧
      (∀ m j, (l m).1 = (Z.X.ptRes z).map j → (g m).1 = y.map j) := by
  obtain ⟨W, i, a, w, _, ha, hiw, haw⟩ := spread_residue _ _ _ _ hy
  have hi : i w.support = z := by rw [← pt.support_pt, hiw, pt.support_ptRes]
  let U := coborder (range i)
  have ho : IsOpen U := i.isLocallyClosed_range.isOpen_coborder
  have hir : z ∈ range i := ⟨_, hi⟩
  have hzu : z ∈ U := subset_coborder hir
  let S := {m | (l m).1.support ∈ U}
  have hs : HolLarge S :=
    .scheme_preimage (fun m => regAt_subtype.mp (hl m)) ho (hd _ ho hzu)
  have hc : Continuous l := continuous_iff_continuousAt.mpr fun m => (hl m).continuousAt
  have hso : IsOpen S :=
    ho.preimage (pt.continuous_support.comp (continuous_subtype_val.comp hc))
  have lift (m : S) : (l m).1 ∈ range i.pt := by
    rw [Hom.range_pt_support, mem_preimage, ← coborder_inter_closure (s := range i)]
    exact ⟨m.2, (le_iff_specializes.mp (hz m)).mem_closed
      isClosed_closure (subset_closure hir)⟩
  choose b hb using lift
  have hwb (m : S) : p.hom.pt (a.pt (b m)) = (t.pt (l m)).1 := by
    rw [← pt.pt_comp, ha, pt.pt_comp, hb]
    rfl
  let g₀ (m : S) : Y.pt s := ⟨a.pt (b m), by
    rw [← p.over, pt.pt_comp, hwb]
    exact (t.pt (l m)).2⟩
  have hg₀ (m) : HolAt g₀ m := by
    have hbm : HolAt b m := by
      rw [← i.regAt_pt_comp_iff, show (fun x => i.pt (b x)) = _ from funext hb]
      exact regAt_subtype.mp ((hl _).comp regAt_subtype_val)
    exact regAt_subtype.mpr ((a.regAt_pt _).comp hbm)
  obtain ⟨g, hg, hw, he⟩ := hs.extend_finite hso p ((t.continuous_pt _).comp hc) hg₀
    (fun m => Subtype.ext (hwb m))
  refine ⟨g, hg, funext hw, ?_, ?_, ?_⟩
  · have hcl : w.support ∈ closure (range (fun m => (b m).support)) := by
      rw [i.isEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage, hi]
      apply mem_closure_iff.mpr
      intro V hV hzV
      obtain ⟨m, hmU, hmV⟩ := (hd _ (ho.inter hV) ⟨hzu, hzV⟩).nonempty
      refine ⟨_, hmV, _, ⟨⟨m, hmU⟩, rfl⟩, ?_⟩
      rw [← pt.support_pt, hb]
    rw [← haw, pt.support_pt]
    refine closure_mono ?_ (image_closure_subset_closure_image a.continuous ⟨_, hcl, rfl⟩)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, congrArg (fun y : Y.pt s => y.1.support) (he m)⟩
  · intro α hα heα
    have hgc := continuous_iff_continuousAt.mpr fun m => (hg m).continuousAt
    funext x
    refine closure_minimal ?_ (isClosed_eq (hgc.comp hα) hgc) (hs.dense x)
    intro m hm
    have em : l (α m) = l m := congrFun heα m
    have hm' : α m ∈ S := by simpa [S, em]
    rw [mem_ofPred]
    rw [Function.comp_apply, he ⟨_, hm'⟩, he ⟨_, hm⟩]
    have eq := i.pt_injective (show i.pt (b ⟨_, hm'⟩) = i.pt (b ⟨_, hm⟩) by simp [hb, em])
    exact Subtype.ext (congrArg a.pt eq)
  · intro m j hem
    have hm : m ∈ S := by
      rw [mem_ofPred, hem, pt.support_map, pt.support_ptRes]
      exact hzu
    have eq : b ⟨_, hm⟩ = w.map j :=
      i.pt_injective (by rw [hb, pt.pt_map, hiw]; exact hem)
    rw [he ⟨_, hm⟩, ← haw, ← pt.pt_map, ← eq]

/-- Associate to a holomorphic l : M → Z(ℂ) and a morphism t : Z → X
a factorization of f := t ∘ l through a normal variety Y finite over X.

Use the generic point z for l (here characterized by a specialization and
a density condition; exists when M is connected). Normalize X in κ(z)
(`normalize_reference`), then use `lift_of_residue`. Besides preserving
continuous symmetries of l, we have a recovery property:

Given a function r at z whose value at some generic l(m) (one mapping to z)
is algebraic over the evaluation field of f(m), we can recover its values
at *all* such generic points l(m') by evaluation at g(m'). Indeed, the
element in κ(z) has to lie in the function field of Y by integral closure,
and the generic-point lifting formula in `lift_of_residue` then shows that
each such value of r agrees with the value of the corresponding function
at the generic point of Y. (Here we represent functions using raw sections,
of which only one stalk value matters.) -/
public theorem lift_normal_recover
    (t : Z ⟶ X) (l : M → Z.pt s) (hl : ∀ m, HolAt l m)
    (z : Z.X) (hz : ∀ m, (l m).1.support ≤ z)
    (hd : ∀ U, IsOpen U → z ∈ U → Dense {m | (l m).1.support ∈ U})
    (d : ℕ) (hdim : Order.height (t.hom z) ≤ d) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (g : M → Y.pt s),
      IsIntegral Y.X ∧ (∀ x, IsDomain (Y.X.Os x) ∧ IsIntegrallyClosed (Y.X.Os x)) ∧
      topologicalKrullDim Y.X ≤ d ∧ IsFinite p.hom ∧
      (∀ m, HolAt g m) ∧ p.pt ∘ g = t.pt ∘ l ∧
      DenseRange (fun m => (g m).1.support) ∧
      (∀ α : M → M, Continuous α → l ∘ α = l → g ∘ α = g) ∧
      ∀ r : Z.X.Raw, (∃ m, (l m).1.support = z ∧
        IsAlgebraic (t.pt (l m)).1.evalField ((l m).1.eval r)) →
      ∃ a : Y.X.Raw, ∀ m, (l m).1.support = z → (g m).1.eval a = (l m).1.eval r := by
  have : CharZero k := letI := s.toRingHom.toAlgebra; CharZero.of_module ℂ
  obtain ⟨Y, p, y, hi, hn, hdY, hp, hy, hyd, hyL⟩ :=
    SFT.normalize_reference t z d hdim
  obtain ⟨g, hg, hw, hc, hs, he⟩ := lift_of_residue t p l hl z hz hd y hy
  refine ⟨Y, p, g, hi, hn, hdY, hp, hg, hw,
    fun x => (le_iff_specializes.mp (hyd x)).mem_closed isClosed_closure hc, hs, ?_⟩
  rintro r ⟨m, hm, ha⟩
  have lift (m : M) (hm : (l m).1.support = z) :
      ∃ j, (l m).1 = (Z.X.ptRes z).map j ∧ (g m).1 = y.map j := by
    have e := (pt.ptRes_map_evalRes' _ _ hm).symm
    exact ⟨_, e, he m _ e⟩
  obtain ⟨j, ej, ej'⟩ := lift m hm
  have hmval : (Z.X.ptRes z).eval r ∈ y.evalField := hyL.mem_evalField j _ (by
    rw [← pt.eval_map, ← ej, ← ej']
    have hsub : (t.pt (l m)).1.evalField ≤ (g m).1.evalField := by
      rw [← show p.pt (g m) = t.pt (l m) from congrFun hw m]
      exact pt.evalField_pt_le p.hom _
    let := (Subfield.inclusion hsub).toAlgebra
    have : IsScalarTower (t.pt (l m)).1.evalField (g m).1.evalField ℂ :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact ha.tower_top _)
  rw [← SetLike.mem_coe, pt.coe_evalField] at hmval
  obtain ⟨a, ea⟩ := hmval
  refine ⟨a, fun n hn => ?_⟩
  obtain ⟨i, ei, ei'⟩ := lift n hn
  rw [ei, ei', pt.eval_map, pt.eval_map, ea]

end OAI.NumberTheory.Transcendence.Analytic

/-! ### Proper parametrizations

Taking t = id. Properness modulo symmetries gives closed image after
lifting too.
-/

namespace OAI.NumberTheory.Transcendence.Analytic

public theorem NormalizeImage.assemblyStep : Connectivity → NormalizeImage := by
  intro _
  constructor
  rintro k _ _ X _ s M _ _ _ d hm f hf hp ⟨u, hdim, hu⟩
  have : CManifold M := ⟨fun m => ⟨d, hm m⟩⟩
  obtain ⟨z, hz, hd⟩ := exists_generic_support fun m =>
    regAt_subtype.mp (hf m).holAt
  have hzu : z ≤ u := by
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure, mem_closure_iff]
    intro U hU hzU
    obtain ⟨m, hmU⟩ := (hd U hU hzU).nonempty
    exact ⟨_, (Scheme.le_iff_specializes.mp (hu m)).mem_open hU hmU, rfl⟩
  obtain ⟨Y, p, g, hi, hn, hdY, hfY, hg, he, hdense, hsym, -⟩ :=
    lift_normal_recover (𝟙 X) f (fun m => (hf m).holAt) z hz hd d
      ((Order.height_mono hzu).trans hdim)
  have hw : p.pt ∘ g = f := by funext m; simpa using congrFun he m
  suffices hc : IsClosed (range g) by
    obtain ⟨hs, hd', hsurj, hloc⟩ :=
      normal_cover hm p hn hdY g hg hdense hc (hw.symm ▸ hf)
    exact ⟨Y, p, g, hi, hs, hd', hfY, hw, hsurj, hloc, hsym⟩
  have := HasBump.locallyCompactSpace (X.pt s)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds (p.pt y)
  obtain ⟨L, hL, hl⟩ := hp K hK
  have hc := (hL.image (continuous_iff_continuousAt.mpr fun m =>
    (hg m).continuousAt)).isClosed
  filter_upwards [(p.continuous_pt s).continuousAt.preimage_mem_nhds hyK,
      hc.isOpen_compl.mem_nhds (compl_subset_compl.mpr (image_subset_range _ _) hy)]
  rintro _ hK' hL' ⟨m, rfl⟩
  obtain ⟨α, hα, eα, hmα⟩ := hl m (by rw [← hw]; exact hK')
  exact hL' ⟨_, hmα, congrFun (hsym _ hα eα) m⟩

end OAI.NumberTheory.Transcendence.Analytic

/-! ### A criterion to algebraize a covering

Let f : M → X(ℂ) be a holomorphic finite covering (more precisely,
proper local isomorphism). For the second application of
`lift_normal_recover`, take l = (f, τ) on a large open S for a
separating analytic function τ and t : Z → X the affine line. Extend the
resulting g : S → Y(ℂ) over M. By `normal_cover`, g too is a finite
covering. If values of τ are algebraic over the evaluation fields, the
recovery property means τ is constant on fibers of g after restricting
to a dense Gδ (here we assume k countable so l generically hits z). Thus
τ is constant on fibers throughout S by Baire, since g is a local
homeomorphism. The separation assumption gives a single-element fiber;
hence g is an isomorphism.
-/

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Type} [Field k] {X : SFT (Sp k)} {s : (Sp k).pt ℂ}
variable {M : Type} [TopologicalSpace M]

private theorem const_on_fiber {N : Type} [TopologicalSpace N] [BaireSpace M]
    {g : M → N} (hg : IsLocalHomeomorph g)
    {S : Set M} (hd : Dense S) (hs : IsGδ S)
    {τ : M → ℂ} (hτ : Continuous τ)
    (h : ∀ x ∈ S, ∀ y ∈ S, g x = g y → τ x = τ y)
    (x y : M) (e : g x = g y) : τ x = τ y := by
  obtain ⟨p, hy, hp⟩ := hg y
  let T := g ⁻¹' p.target
  have hT := p.open_target.preimage hg.continuous
  have : BaireSpace T := hT.baireSpace
  let i : T → M := (↑)
  let q := p.symm ∘ g ∘ i
  have hi : IsOpenEmbedding i := hT.isOpenEmbedding_subtypeVal
  have hqo : IsOpenMap q := by
    intro V hV
    rw [image_comp]
    exact p.symm.isOpen_image_of_subset_source
      ((hg.isOpenMap.comp hi.isOpenMap) _ hV)
      (image_subset_iff.mpr fun z _ => z.2)
  have hqc : Continuous q :=
    p.symm.continuousOn.comp_continuous (hg.continuous.comp hi.continuous) (fun z => z.2)
  have hT' : Dense (i ⁻¹' S ∩ q ⁻¹' S) :=
    Dense.inter_of_Gδ (hs.preimage hi.continuous) (hs.preimage hqc)
      (hd.preimage hi.isOpenMap) (hd.preimage hqo)
  have eq (z : T) : τ (i z) = τ (q z) := by
    refine closure_minimal ?_ (isClosed_eq (hτ.comp hi.continuous) (hτ.comp hqc)) (hT' z)
    rintro w ⟨hw, hw'⟩
    exact h _ hw _ hw' ((p.right_inv w.2).symm.trans (congrFun hp.symm _))
  have hxt : g x ∈ p.target := (e.trans (congrFun hp y)).symm ▸ p.map_source hy
  simpa [i, q, e, show g y = p y from congrFun hp y, p.left_inv hy] using eq ⟨x, hxt⟩

private theorem homeo {N : Type} [TopologicalSpace N] [PathConnectedSpace M]
    {g : M → N} (hg : IsCoveringMap g) (hs : Function.Surjective g)
    (x : M) (hu : ∀ y, g y = g x → y = x) : IsHomeomorph g := by
  refine ⟨hg.continuous, hg.isOpenMap, ?_, hs⟩
  intro y z e
  let P := ((PathConnectedSpace.somePath z x).map hg.continuous)
  apply congrArg Subtype.val (a₁ := (⟨y, e⟩ : g ⁻¹' {g z})) (a₂ := ⟨z, rfl⟩)
  apply (hg.monodromy_bijective (⟦P⟧)).injective
  exact (fun (u v : g ⁻¹' {g x}) =>
    Subtype.ext ((hu _ u.2).trans (hu _ v.2).symm)) _ _

variable [Plots M]

open AffineSpace

private theorem graph {f : M → X.pt s} (hf : ∀ m, HolAt f m)
    {τ : M → ℂ} (hτ : ∀ m, HolAt τ m) :
    ∃ (Z : SFT (Sp k)) (t : Z ⟶ X) (l : M → Z.pt s) (r : Z.X.Raw),
      (∀ m, HolAt l m) ∧ t.pt ∘ l = f ∧ ∀ m, (l m).1.eval r = τ m := by
  let q := 𝔸(Unit; X.X) ↘ X.X
  have : IsSFT (q ≫ X.π) := ⟨⟩
  let Z := SFT.mk _ (q ≫ X.π)
  let t : Z ⟶ X := ⟨q, rfl⟩
  let l (m : M) : Z.pt s := ⟨pt (f m).1 (fun _ => τ m), by
    change (q ≫ X.π).pt (pt _ _) = s
    rw [Scheme.pt.pt_comp, pt_over]
    exact (f m).2⟩
  refine ⟨Z, t, l, raw X.X (), fun m => regAt_subtype.mpr
    (regAt_pt (regAt_subtype.mp (hf m)) ?_), funext fun _ => Subtype.ext (pt_over ..),
    fun m => ?_⟩
  · exact regAt_pi.mpr fun _ => hτ _
  · exact (eval_raw (pt (f m).1 (fun _ => τ m)) ()).trans (congrFun (ptCoord_pt ..) ())

variable [Countable k]

private theorem lift_graph [CManifold M] [BaireSpace M] [ConnectedSpace M]
    (d : ℕ) (hd : ∀ x : X.X, Order.height x ≤ d)
    {f : M → X.pt s} (hf : ∀ m, HolAt f m)
    {τ : M → ℂ} (hτ : ∀ m, HolAt τ m)
    (ha : ∀ m, IsAlgebraic (f m).1.evalField (τ m)) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (g : M → Y.pt s),
      IsIntegral Y.X ∧ (∀ x, IsDomain (Y.X.Os x) ∧ IsIntegrallyClosed (Y.X.Os x)) ∧
      topologicalKrullDim Y.X ≤ d ∧ IsFinite p.hom ∧
      (∀ m, HolAt g m) ∧ p.pt ∘ g = f ∧
      DenseRange (fun m => (g m).1.support) ∧
      (IsLocalHomeomorph g → ∀ m n, g m = g n → τ m = τ n) := by
  obtain ⟨Z, t, l, r, hl, he, hr⟩ := graph hf hτ
  have hl₀ : ∀ m, HolAt (fun n => (l n).1) m := fun m => regAt_subtype.mp (hl m)
  obtain ⟨z, hz, hz'⟩ := exists_generic_support hl₀
  have := Z.π.firstCountableTopology
  obtain ⟨hL, hG⟩ := generic_support_large hl₀ hz hz'
  obtain ⟨Y, p, g, hi, hn, hdY, hp, hg, hgf, hdense, -, hrec⟩ :=
    lift_normal_recover t l hl z hz hz' d (hd _)
  obtain ⟨m, hm⟩ := hL.dense.nonempty
  obtain ⟨a, ha'⟩ := hrec r ⟨m, hm, by rw [hr, show t.pt (l m) = f m from congrFun he m]; exact ha m⟩
  refine ⟨Y, p, g, hi, hn, hdY, hp, hg, hgf.trans he, hdense, fun hlh =>
    const_on_fiber hlh hL.dense hG
      (continuous_iff_continuousAt.mpr fun m => (hτ m).continuousAt) ?_⟩
  intro x hx y hy e
  rw [← hr x, ← hr y, ← ha' _ hx, ← ha' _ hy, e]

omit [Countable k] in
public theorem _root_.AlgebraicGeometry.SFT.Hom.etale_of_holIsoAt
    {Y : SFT (Sp k)} [Smooth X.π] [Smooth Y.π]
    (p : Y ⟶ X) (s : (Sp k).pt ℂ) (h : ∀ y : Y.pt s, HolIsoAt p.pt y) : Etale p.hom := by
  have ho : IsOpen {y | p.hom.EtaleAt y} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => Scheme.Hom.EtaleAt.eventually hy
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro y
  by_contra hy
  obtain ⟨q, hq⟩ := Y.π.exists_geom_of_locallyClosed s (U := {y | p.hom.EtaleAt y}ᶜ)
    ⟨y, hy⟩ ho.isClosed_compl.isLocallyClosed
  exact hq ((p.hom.etaleAt_iff_holIsoAt p.over
    (Y.π.smoothAt _) (X.π.smoothAt _)).mpr (h q))

variable [IsAlgClosed k] [T2Space M] [ConnectedSpace M]
variable [Smooth X.π] [PreconnectedSpace X.X]

/-- Algebraize a proper holomorphic local isomorphism,
given an auxiliary analytic function τ (on a large open). The values
should be algebraic over the values of algebraic functions on the base,
and τ should distinguish some point from every other point in the same
fiber. -/
public theorem algebraize_of_separator [Connectivity]
    {f : M → X.pt s} (hf : ∀ m, HolIsoAt f m) (hp : IsProperMap f)
    {S : Set M} (ho : IsOpen S) (hl : HolLarge S)
    {τ : S → ℂ} (hτ : ∀ m, HolAt τ m)
    (ha : ∀ m : S, IsAlgebraic (f m).1.evalField (τ m))
    (x : S) (hsat : ∀ m, f m = f x → m ∈ S)
    (hsep : ∀ m : S, f m = f x → τ m = τ x → m = x) :
    ∃ (Y : SFT (Sp k)) (p : Y ⟶ X) (e : M ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f := by
  let d := X.π.rdim (f x).1.support
  have hdim (z : X.X) : d = X.π.rdim z :=
    X.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _
  have hd (z : X.X) : Order.height z ≤ d := (hdim z).symm ▸ (X.π.smoothAt z).height_le
  have hm (m) : HasDim m d :=
    (hf m).hasDim_iff.mpr ((hdim _).symm ▸ X.π.hasDim_an (f m))
  have : CManifold M := ⟨fun m => ⟨d, hm m⟩⟩
  have := CManifold.lpc M
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hl.connected
  have : CManifold S := cManifold_subtype ho
  have := HasBump.locallyCompactSpace S
  obtain ⟨Y, p, g₀, hi, hn, hdY, hfin, hg₀, hw₀, hden, hconst⟩ :=
    lift_graph d hd (fun m : S => (hf m).holAt.comp regAt_subtype_val) hτ ha
  obtain ⟨g, hg, hw, he⟩ := hl.extend_finite ho p hp.continuous hg₀ (congrFun hw₀)
  replace hw : p.pt ∘ g = f := funext hw
  have hdense : DenseRange (fun m => (g m).1.support) := by
    apply hden.mono
    rintro _ ⟨m, rfl⟩
    exact ⟨m, congrArg (fun y : Y.pt s => y.1.support) (he m)⟩
  have hprop : IsProperMap g := isProperMap_of_comp_of_t2
    (continuous_iff_continuousAt.mpr fun m => (hg m).continuousAt)
    (p.continuous_pt s) (hw.symm ▸ hp)
  obtain ⟨hsY, -, hsurj, hloc⟩ := normal_cover hm p hn hdY g hg hdense
    hprop.isClosedMap.isClosed_range (fun m => hw.symm ▸ (hf m).holImmersionAt)
  have het : Etale p.hom := p.etale_of_holIsoAt s (fun y => by
    obtain ⟨m, rfl⟩ := hsurj y
    exact (hloc m).comp_iff.mp (hw.symm ▸ hf m))
  have lh := HolIsoAt.isLocalHomeomorph hloc
  have lh₀ : IsLocalHomeomorph g₀ := by
    rw [← show g ∘ (↑) = g₀ from funext he]
    exact lh.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have hh : IsHomeomorph g := homeo
    (Curves.FinCovering.of_proper hprop lh).covering hsurj x (fun m em => by
      have ef : f m = f x := hw ▸ congrArg p.pt em
      exact congrArg Subtype.val (hsep ⟨m, hsat m ef⟩ ef
        (hconst lh₀ _ _ (by rw [← he, ← he]; exact em))))
  exact ⟨Y, p, hh.homeomorph _, hfin, het, hw⟩

end OAI.NumberTheory.Transcendence.Analytic
