module

public import OAI.NumberTheory.Transcendence.Curves.Scheme.LiftPath
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Curves.Algebra
import OAI.NumberTheory.Transcendence.Curves.SolMaps
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! # Generating paths by lifting lines in étale charts -/

open CategoryTheory Limits AlgebraicGeometry SFT Topology Set
open scoped unitInterval

namespace AlgebraicGeometry.SFT

section
variable {S : Scheme.{0}} {X Y Z P : SFT S}
  {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

public lemma isEmbedding_pt_of_pb (h : IsPullback i j f g) (s : S.pt ℂ) :
    IsEmbedding (fun x : P.pt s => (i.pt x, j.pt x)) := by
  exact .of_comp
    ((i.continuous_pt s).prodMk (j.continuous_pt s))
    (continuous_subtype_val.prodMap continuous_subtype_val)
    ((isPullback_hom h).isEmbedding_pt.comp IsEmbedding.subtypeVal)

set_option backward.isDefEq.respectTransparency false in
public lemma exists_pt_of_pb (h : IsPullback i j f g)
    {R : Type} [CommRing R] {s : S.pt R}
    {x : X.pt s} {y : Y.pt s} (e : f.pt x = g.pt y) :
    ∃ p : P.pt s, i.pt p = x ∧ j.pt p = y :=
  ⟨⟨(isPullback_hom h).ptLift x.val y.val (congrArg Subtype.val e),
    by rw [← i.pt_over, IsPullback.ptLift_fst]; exact x.property⟩,
    Subtype.ext ((isPullback_hom h).ptLift_fst x.val y.val (congrArg Subtype.val e)),
    Subtype.ext ((isPullback_hom h).ptLift_snd x.val y.val (congrArg Subtype.val e))⟩

end

variable {k : Type} [Field k] {s : (Sp k).pt ℂ}
  {X Y Z P : SchFT k}
  {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

public lemma exists_ratPath_of_pb (h : IsPullback i j f g)
    {x x' : X.ratPt} {y y' : Y.ratPt}
    (γ : Path (X.ratMap s x) (X.ratMap s x'))
    (δ : Path (Y.ratMap s y) (Y.ratMap s y'))
    (e : ∀ t, f.pt (γ t) = g.pt (δ t)) :
    ∃ a b : P.ratPt, ∃ p : Path (P.ratMap s a) (P.ratMap s b),
      i.pt a = x ∧ j.pt a = y ∧ i.pt b = x' ∧ j.pt b = y' ∧
        (∀ t, i.pt (p t) = γ t) ∧ ∀ t, j.pt (p t) = δ t := by
  have e₀ : f.pt x = g.pt y := Z.ratMap_injective s (by simpa using e 0)
  have e₁ : f.pt x' = g.pt y' := Z.ratMap_injective s (by simpa using e 1)
  obtain ⟨a,rfl,rfl⟩ := exists_pt_of_pb h e₀
  obtain ⟨b,rfl,rfl⟩ := exists_pt_of_pb h e₁
  choose p hp hq using fun t => exists_pt_of_pb h (e t)
  have hh := isEmbedding_pt_of_pb h s
  refine ⟨a, b, ⟨⟨p, ?_⟩, ?_, ?_⟩, rfl, rfl, rfl, rfl, hp, hq⟩
  · exact hh.continuous_iff.mpr ((γ.continuous.prodMk δ.continuous).congr
      (fun t => Prod.ext (hp t).symm (hq t).symm))
  · change p 0 = _
    apply hh.injective
    simp [hp, hq]
  · change p 1 = _
    apply hh.injective
    simp [hp, hq]

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k] {ι : k →+* ℂ}
local notation "s" => Sp.pt ι

section
variable {X U Z C : SchFT k}

/-- A path in an affine chart whose projection lifts to a curve. -/
public lemma ViaCurve.of_etale [CurveComponents] [CharZero k] [IsAlgClosed k]
    {x y : X.ratPt} {p : Path (X.ratMap s x) (X.ratMap s y)}
    [IsAffine U.X] (j : U ⟶ X)
    {u v : U.ratPt} (γ : Path (U.ratMap s u) (U.ratMap s v))
    (hp : ∀ t, j.pt (γ t) = p t)
    [IsAffine Z.X] (f : U ⟶ Z) [Etale f.hom]
    [IsAffine C.X] [Smooth C.π] (hd : ∀ z, C.π.rdim z = 1) (g : C ⟶ Z)
    {a b : C.ratPt} (hne : a ≠ b)
    (δ : Path (C.ratMap s a) (C.ratMap s b))
    (h : ∀ t, f.pt (γ t) = g.pt (δ t)) :
    ViaCurve ι (.mk p) := by
  have sq := IsPullback.of_hasPullback f g
  have sq' := isPullback_hom sq
  have : Etale (pullback.snd f g).hom :=
    MorphismProperty.of_isPullback (P := @Etale) sq' inferInstance
  have : Smooth (pullback f g).π := by
    rw [← (pullback.snd f g).over]
    infer_instance
  have : IsAffineHom (pullback.snd f g).hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq' inferInstance
  have := isAffine_of_isAffineHom (pullback.snd f g).hom
  obtain ⟨a,b,ε,-,rfl,-,rfl,he,-⟩ := exists_ratPath_of_pb sq γ δ h
  refine ViaCurve.of_lift ?_ (pullback.fst f g ≫ j)
    (fun e => hne (congrArg _ e)) ε (fun t => by rw [pt_comp, he, hp])
  intro z
  rw [← (pullback.snd f g).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,
    hd, zero_add]

end

open Polynomial AffineSpace
variable {n : Type} [Fintype n]

local notation "An" => affSpace n (Sp k)
local notation "coord" => affSpacePtHomeo n s

private lemma coord_ratMap (x : (An).ratPt) (i : n) :
    coord ((An).ratMap s x) i = ι (ptCoord x.val i) := by
  change ptCoord .. = _
  rw [val_ratMap, ptCoord_map, Sp.toRingHom_pt]

local notation "L" => aff k k[X]

private lemma line_input (ι : k →+* ℂ) :
    ∃ a b : Sol (.id k) k[X], ∃ p : Path (a.map ι : Sol ι _) (b.map ι),
      a ≠ b ∧ ∀ t : I, p t X = (t : ℝ) := by
  let a (r : k) := (Sol.polynomialEquiv (.id k)).symm r
  have ha (r : k) : a r X = r := (Sol.polynomialEquiv _).apply_symm_apply r
  let f := Sol.polynomialHomeo ι
  refine ⟨a 0, a 1, ⟨⟨fun t => f.symm (t : ℝ), ?_⟩, ?_, ?_⟩, ?_,
    fun t => f.apply_symm_apply (t : ℝ)⟩
  · fun_prop
  · apply f.injective
    change f (f.symm ((0:I) : ℝ)) = ι (a 0 X)
    simp [ha]
  · apply f.injective
    change f (f.symm ((1:I) : ℝ)) = ι (a 1 X)
    simp [ha]
  · exact (Sol.polynomialEquiv _).symm.injective.ne zero_ne_one

private lemma line (x y : (An).ratPt) :
    ∃ (g : L ⟶ An) (a b : (L).ratPt)
      (δ : Path ((L).ratMap s a) ((L).ratMap s b)),
      a ≠ b ∧ ∀ t, coord (g.pt (δ t)) =
        Path.segment (coord ((An).ratMap s x)) (coord ((An).ratMap s y)) t := by
  let v (i : n) : k[X] :=
    algebraMap k _ (ptCoord x.val i) + Polynomial.X *
      (algebraMap k _ (ptCoord y.val i) - algebraMap k _ (ptCoord x.val i))
  let w := AffineSpace.pt (Sp.pt (algebraMap k _)) v
  let g : L ⟶ An := ⟨w.hom, congrArg Scheme.pt.hom (pt_over _ v)⟩
  obtain ⟨a,b,p,hne,hp⟩ := line_input ι
  refine ⟨g, a.affPt, b.affPt,
    (p.map Sol.continuous_affPt).cast (a.affPt_ratMap) (b.affPt_ratMap),
    Sol.affPt_bijective.injective.ne hne, ?_⟩
  intro t
  funext i
  change ptCoord (w.map (p t).toRingHom) i = _
  rw [ptCoord_map, ptCoord_pt, Path.segment_apply, AffineMap.lineMap_apply]
  rw [vsub_eq_sub, vadd_eq_add]
  simp only [v, Sol.coe_toRingHom, map_add, map_mul, map_sub, Sol.commutes, hp, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, coord_ratMap, Complex.real_smul]
  exact add_comm ..

private lemma segment_lift {T : Type} [TopologicalSpace T]
    {f : T → (n → ℂ)} (hf : IsLocalHomeomorph f) (z : T) :
    ∃ W : Set T, IsOpen W ∧ z ∈ W ∧ IsSimplyConnected W ∧
      ∀ u ∈ W, ∀ v ∈ W, ∃ γ : Path u v, range γ ⊆ W ∧
        ∀ t, f (γ t) = Path.segment (f u) (f v) t := by
  obtain ⟨e, hz, rfl⟩ := hf z
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hz)
  let B := Metric.ball (e z) r
  have hm : e z ∈ B := Metric.mem_ball_self hr
  have hc : Convex ℝ B := convex_ball ..
  refine ⟨e.symm '' B, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub,
    ⟨_, hm, e.left_inv hz⟩, ?_, ?_⟩
  · have : ContractibleSpace B := hc.contractibleSpace ⟨_,hm⟩
    have : ContractibleSpace ↥(e.symm '' B) :=
      (e.symm.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
    unfold IsSimplyConnected
    infer_instance
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [e.right_inv (hsub hu), e.right_inv (hsub hv)]
    have hs : range (Path.segment u v) ⊆ B := by
      rw [Path.range_segment]
      exact hc.segment_subset hu hv
    refine ⟨(Path.segment u v).map' (e.symm.continuousOn.mono (hs.trans hsub)), ?_,
      fun t => e.right_inv (hsub (hs (mem_range_self t)))⟩
    rintro _ ⟨t,rfl⟩
    exact mem_image_of_mem _ (hs (mem_range_self t))

variable {X : SchFT k}

private lemma chart [Smooth X.π] (z : X.pt s) :
    ∃ (U : SchFT k) (j : U ⟶ X) (n : Type) (_ : Fintype n)
      (f : U ⟶ affSpace n (Sp k)), IsAffine U.X ∧ IsOpenImmersion j.hom ∧
      z ∈ range j.pt ∧ Etale f.hom := by
  obtain ⟨W, hw, f, hf, over⟩ := (X.π.smoothAt z.val.support).exists_affineSpace
  obtain ⟨V,hV,hv,hvw⟩ := exists_isAffineOpen_mem_and_subset hw
  change V ≤ W at hvw
  have : IsAffine V.toScheme := hV
  have : IsSFT (V.ι ≫ X.π) := {}
  let U : SchFT k := ⟨_, V.ι ≫ X.π⟩
  let j : U ⟶ X := ⟨V.ι, rfl⟩
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion V.ι)
  refine ⟨U, j, ULift (Fin _), inferInstance, ⟨X.X.homOfLE hvw ≫ f, ?_⟩, hV,
    inferInstance, ?_, (inferInstance : Etale (X.X.homOfLE hvw ≫ f))⟩
  · rw [Category.assoc, over, Scheme.homOfLE_ι_assoc]
  · rw [j.mem_range_analytic_pt]
    change _ ∈ range V.ι
    rw [V.range_ι]
    exact hv

variable [CurveComponents]

public lemma local_viaCurve [CharZero k] [IsAlgClosed k]
    (etale : ∀ {U V : SchFT k} (f : U ⟶ V), Etale f.hom →
      IsLocalHomeomorph (f.pt : U.pt s → V.pt s))
    [Smooth X.π] (z : X.pt s) :
    ∃ W ∈ 𝓝 z, ∀ x y : X.ratPt, ∀ p : Path (X.ratMap s x) (X.ratMap s y),
      range p ⊆ W → ViaCurve ι (.mk p) := by
  obtain ⟨U,j,m,_,f,_,_,⟨z,rfl⟩,hf⟩ := chart z
  let c := affSpacePtHomeo m s
  obtain ⟨W,hw,hz,hc,hseg⟩ := segment_lift (c.isLocalHomeomorph.comp (etale f hf)) z
  refine ⟨j.pt '' W, ((j.isOpenEmbedding_pt s).isOpenMap W hw).mem_nhds
    (mem_image_of_mem _ hz), ?_⟩
  intro x y p hp
  obtain ⟨x,y,γ,rfl,rfl,hγ⟩ := j.lift_ratPath p (hp.trans (image_subset_range ..))
  have hγ' : range γ ⊆ W := by
    rintro _ ⟨t,rfl⟩
    exact (j.isEmbedding_pt s).injective.mem_set_image.mp
      (hp ⟨t, (hγ t).symm⟩)
  obtain ⟨δ,hδ,hline⟩ := hseg _ (hγ' γ.source_mem_range) _ (hγ' γ.target_mem_range)
  let push (q : Path (U.ratMap s x) (U.ratMap s y)) :=
    (q.map (j.continuous_pt s)).cast (pt_ratMap ..).symm (pt_ratMap ..).symm
  have heq : Path.Homotopic.Quotient.mk p = .mk (push δ) := by
    rw [← show push γ = p from Path.ext (funext hγ)]
    exact congrArg (fun q =>
      (q.map ⟨_, j.continuous_pt s⟩).cast (pt_ratMap ..).symm (pt_ratMap ..).symm)
      (path_class_eq hc hγ' hδ)
  rw [heq]
  obtain ⟨g,a,b,ε,hne,hg⟩ := line (ι := ι) (f.pt x) (f.pt y)
  have : Smooth (L).π := SmoothCurve.smooth_aff ..
  refine ViaCurve.of_etale j δ (fun _ => rfl) f SmoothCurve.rdim_aff g hne ε ?_
  intro t
  apply c.injective
  exact (hline t).trans ((congrArg₂ (fun r w => Path.segment (c r) (c w) t)
    (pt_ratMap s f x) (pt_ratMap s f y)).trans (hg t).symm)

local notation "sQ" => Sp.pt (algebraMap qbar ℂ)

/-- Reduction to standard analytification facts. -/
public theorem curvePathGeneration
    (etale : ∀ {U V : SchFT qbar} (f : U ⟶ V), Etale f.hom →
      IsLocalHomeomorph (f.pt : U.pt sQ → V.pt sQ))
    (lpc : ∀ X : SchFT qbar, Smooth X.π → LocallyPathConnectedSpace (X.pt sQ))
    (density : ∀ X : SchFT qbar, Smooth X.π → DenseRange (X.ratMap sQ)) :
    CurvePathGeneration where
  local_viaCurve _ _ := local_viaCurve etale
  induction X hX P hP hT := by
    have := lpc X hX
    refine path_induction_dense (density X hX) P hT ?_
    intro z
    obtain ⟨W,hW,hw⟩ := local_viaCurve etale z
    exact ⟨W,hW,fun x y p hp => hP _ _ _ (hw x y p hp)⟩

end OAI.NumberTheory.Transcendence.Curves
