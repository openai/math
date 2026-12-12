module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Deep.Weil.NodeBlow
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Weil pencil: resolution

Select a split center for each bad closed point, using the split cone chart
of `NodeCone`. Each such point is isolated among bad closed points, so there
are finitely many. Blow up the union and verify the necessary conditions
via `NodeBlow`.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node

section Sums

variable {X S : Scheme.{0}} {ι : Type}

variable {F : ι → Scheme.{0}}

lemma openSigma (F : ι → Scheme.{0}) (i : ι) : IsOpenImmersion (Sigma.ι F i) :=
  (sigmaOpenCover F).map_prop i

lemma sigmaPoint (x : ↥(∐ F)) : ∃ i y, (Sigma.ι F i) y = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk F).surjective x
  exact ⟨i, y, (sigmaMk_mk ..).symm⟩

lemma sigmaClosed [Finite ι] (f : ∀ i, F i ⟶ X) [∀ i, IsClosedImmersion (f i)]
    (h : ∀ i j a b, f i a = f j b → i = j) : IsClosedImmersion (Sigma.desc f) := by
  have : SurjectiveOnStalks (Sigma.desc f) :=
    IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance
  have e (i x) : Sigma.desc f (Sigma.ι F i x) = f i x := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  refine ⟨.of_continuous_injective_isClosedMap (Sigma.desc f).continuous ?_ ?_⟩
  · intro x y he
    obtain ⟨i, a, rfl⟩ := sigmaPoint x
    obtain ⟨j, b, rfl⟩ := sigmaPoint y
    rw [e, e] at he
    obtain rfl := h _ _ _ _ he
    rw [(f i).isClosedEmbedding.injective he]
  intro s hs
  have : (Sigma.desc f '' s) = ⋃ i, f i '' (Sigma.ι F i ⁻¹' s) := by
    apply Set.Subset.antisymm _ (Set.iUnion_subset _)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, y, rfl⟩ := sigmaPoint x
      exact Set.mem_iUnion.mpr ⟨i, y, hx, (e i y).symm⟩
    · rintro i _ ⟨y, hy, rfl⟩
      exact ⟨_, hy, e i y⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (f i).isClosedEmbedding.isClosedMap _ (hs.preimage (Sigma.ι F i).continuous)

variable [Finite ι]

lemma sigmaPb {G : ι → Scheme.{0}} {f : X ⟶ S} (g : ∐ F ⟶ S)
    (a : ∀ i, G i ⟶ X) (b : ∀ i, G i ⟶ F i)
    (h : ∀ i, IsPullback (a i) (b i) f (Sigma.ι F i ≫ g)) :
    IsPullback (Sigma.desc a) (Sigma.desc fun i => b i ≫ Sigma.ι F i) f g :=
  (FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct F)).isPullback_of_isColimit_left
    _ g f a b h (coproductIsCoproduct G) (fun _ => rfl)


variable {Z W P : Scheme.{0}}

abbrev baseFamily (ι : Type) (S : Scheme.{0}) := fun _ : ι => S

lemma sigmaExceptional
    {f : ∐ baseFamily ι S ⟶ S} {g : X ⟶ S}
    (hf : ∀ i, Sigma.ι (baseFamily ι S) i ≫ f = 𝟙 _)
    {a : P ⟶ ∐ baseFamily ι S} {b : P ⟶ X} (sq : IsPullback a b f g)
    {r : W ⟶ Z} {n : ∐ baseFamily ι S ⟶ Z}
    (h : ∀ i, ∃ e, IsPullback e g r (Sigma.ι (baseFamily ι S) i ≫ n)) :
    ∃ e, IsPullback a e n r := by
  choose e he using h
  have h₁ := (sigmaPb (G := baseFamily ι X) _ e (fun _ => g) he).flip
  have h₂ := (sigmaPb (G := baseFamily ι X) (f := g) f (fun _ => 𝟙 _) (fun _ => g)
      (fun i => by rw [hf]; exact .of_horiz_isIso ⟨by simp⟩)).flip
  let eq := h₂.isoIsPullback _ _ sq
  refine ⟨eq.inv ≫ Sigma.desc e, h₁.of_iso eq (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)⟩
  · rw [Iso.refl_hom, Category.comp_id]
    exact (h₂.isoIsPullback_hom_fst _ _ sq).symm
  · simp

end Sums

variable {R : Type} [CommRing R]

lemma sigma_split {ι : Type} [Finite ι] (f : ∐ baseFamily ι (Sp R) ⟶ Sp R)
    [IsSFT f] (hf : ∀ i, Sigma.ι _ i ≫ f = 𝟙 _) : SplitPoints ⟨_, f⟩ := by
  refine ⟨ι, inferInstance, fun i => ⟨Sigma.ι (baseFamily ι (Sp R)) i, hf i⟩, fun k _ x => ⟨?_, ?_⟩⟩
  · intro i j e
    have he := congrArg (fun z => z.val.support) e
    exact congrArg Sigma.fst ((sigmaι_eq_iff (baseFamily ι (Sp R)) i j x.support x.support).mp he)
  · rintro ⟨y, hy⟩
    change (∐ baseFamily ι (Sp R)).pt k at y
    change f.pt y = x at hy
    obtain ⟨i, a, ha⟩ := sigmaPoint y.support
    have := openSigma (baseFamily ι (Sp R)) i
    obtain ⟨z, rfl⟩ := (Scheme.pt.mem_range_pt_iff (Sigma.ι (baseFamily ι (Sp R)) i) _).mpr ⟨a, ha⟩
    rw [← Scheme.pt.pt_comp, hf] at hy
    change z = x at hy
    refine ⟨i, Subtype.ext ?_⟩
    exact congrArg (Sigma.ι (baseFamily ι (Sp R)) i).pt hy.symm

section Strict
open IsLocalRing

variable [IsLocalRing R] {k : Type} [Field k] (σ : R →+* k)

lemma strict [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed k]
    (hs : Function.Surjective σ) : IsStrictCenter (X := Sp R) (closedPoint R) := by
  have := IsLocalHom.of_surjective σ hs
  have surj : Function.Surjective (ResidueField.lift σ) := by
    intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨residue R a, rfl⟩
  have : IsAlgClosed (ResidueField R) :=
    IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨(ResidueField.lift σ).injective, surj⟩).symm
  have : HenselianLocalRing R := ⟨fun f hf a h h' =>
    HenselianRing.is_henselian f hf a h (h'.map _)⟩
  have : StrictHenselian R := ⟨inferInstance⟩
  exact isStrictCenter_closedPoint _

lemma closedImage (Z : SchFT R) [IsProper Z.π] (a : Z.X) (ha : IsClosed {a}) :
    Z.π a = closedPoint R := by
  have him : IsClosed {Z.π a} := Set.image_singleton ▸ Z.π.isClosedMap _ ha
  exact Eq.symm ((specializes_closedPoint (Z.π a)).mem_closed him rfl)

lemma closedLift [IsAlgClosed k] (hs : Function.Surjective σ)
    (Z : SchFT R) [IsProper Z.π] (a : Z.X) (ha : IsClosed {a}) :
    ∃ x : Z.pt (Sp.pt σ), x.val.support = a := by
  have : IsClosedImmersion (Sp.map σ) :=
    IsClosedImmersion.spec_of_surjective _ hs
  have := IsLocalHom.of_surjective σ hs
  have e : Z.π a = Sp.map σ (closedPoint k) :=
    (closedImage Z a ha).trans (Spec_closedPoint (f := CommRingCat.ofHom σ)).symm
  obtain ⟨t, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e
  let j := pullback.fst Z.π (Sp.map σ)
  have ht : IsClosed {t} := by
    rw [show ({t} : Set _) = j ⁻¹' {j t} by
      ext
      exact j.isClosedEmbedding.injective.eq_iff.symm]
    exact ha.preimage j.continuous
  let q := pointOfClosedPoint (pullback.snd Z.π (Sp.map σ)) t ht
  have w : (q ≫ j) ≫ Z.π = Sp.map σ := by
    rw [Category.assoc, pullback.condition]
    simp [q]
  refine ⟨⟨⟨q ≫ j⟩, Scheme.pt.ext w⟩, ?_⟩
  exact congrArg j (pointOfClosedPoint_apply ..)

end Strict

open IsLocalRing

lemma centers [IsLocalRing R] [IsNoetherianRing R]
    {Z : SchFT R} {d : ℕ} [IsProper Z.π]
    (hb : IsStrictCenter (X := Sp R) (closedPoint R))
    (localModel : ∀ x, IsClosed {x} → Good d Z.π x ∨ IsNode d Z.π x) :
    ∃ (ι : Type) (_ : Finite ι) (n : ∐ baseFamily ι (Sp R) ⟶ Z.X),
      IsClosedImmersion n ∧
      (∀ i, SplitChart Z.π d (Sigma.ι (baseFamily ι (Sp R)) i ≫ n)) ∧
      (∀ x, IsClosed {x} → x ∉ Set.range n → Good d Z.π x) := by
  let I : Set Z.X := {x | IsClosed {x} ∧ ¬ Good d Z.π x}
  have ex (x : I) : ∃ s, SplitChart Z.π d s ∧ s (closedPoint R) = x :=
    split hb (closedImage _ _ x.2.1) ((localModel _ x.2.1).resolve_left x.2.2)
  choose s hs es using ex
  have cl (x : I) : IsClosedImmersion (s x) := (hs x).closed
  have uniq (x y : I) (h : (y : Z.X) ∈ Set.range (s x)) : y = x := by
    obtain ⟨a, ea⟩ := h
    have : a = closedPoint R := by
      have e := closedImage _ _ y.2.1
      rw [← ea, ← Scheme.Hom.comp_apply, (hs x).section_eq] at e
      exact e
    exact Subtype.ext (ea.symm.trans ((congrArg (s x) this).trans (es x)))
  have finite : I.Finite := by
    apply (TopologicalSpace.NoetherianSpace.isCompact _).finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro a ha
    obtain ⟨V, hV, hv⟩ := (hs ⟨a,ha⟩).good_near
    refine ⟨V, V.isOpen, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨hV ⟨_, es _⟩, ha⟩)⟩
    rintro b ⟨hb, hbI⟩
    exact congrArg Subtype.val (uniq ⟨a,ha⟩ ⟨b,hbI⟩ (by
      by_contra hn
      exact hbI.2 (hv b hb hn)))
  have : Finite I := finite
  have disj (x y : I) (a b) (e : s x a = s y b) : x = y := by
    apply uniq
    rw [← es x]
    exact ((specializes_closedPoint a).map (s x).continuous).mem_closed
      (s y).isClosedEmbedding.isClosed_range ⟨b, e.symm⟩
  refine ⟨I, finite, Sigma.desc s, sigmaClosed s disj, fun i => by rw [Sigma.ι_comp_desc]; exact hs i,
    fun x hx hn => ?_⟩
  by_contra hh
  let i : I := ⟨x,hx,hh⟩
  let z : ↥(baseFamily I (Sp R) i) := closedPoint R
  exact hn ⟨Sigma.ι (baseFamily I (Sp R)) i z,
    (congrArg (fun f => f z) (Sigma.ι_comp_desc s i)).trans (es i)⟩

open Scheme.IdealSheafData

variable [IsNoetherianRing R]

lemma assemble (Z : SchFT R) [IsProjective Z.π] (d : ℕ)
    {ι : Type} [Finite ι] (n : ∐ baseFamily ι (Sp R) ⟶ Z.X) [IsClosedImmersion n]
    (hc : ∀ i, SplitChart Z.π d (Sigma.ι (baseFamily ι (Sp R)) i ≫ n))
    (hg : ∀ x, IsClosed {x} → x ∉ Set.range n → Good d Z.π x)
    {W : Scheme.{0}} (r : W ⟶ Z.X) (hr : n.ker.IsBlowup r)
    [IsProper r] [IsProjective (r ≫ Z.π)]
    (hopen : IsOpen {x | Good d (r ≫ Z.π) x}) :
    Nonempty (Resolution Z d) := by
  let D := baseFamily ι (Sp R)
  have op (i : ι) := openSigma D i
  have hn (i : ι) : Sigma.ι D i ≫ n ≫ Z.π = 𝟙 _ := by
    rw [← Category.assoc]
    exact (hc i).section_eq
  have : Etale (n ≫ Z.π) := by
    have : ∀ i, IsAffine ((sigmaOpenCover D).X i) := fun _ =>
      inferInstanceAs (IsAffine (Sp R))
    apply HasRingHomProperty.of_source_openCover (P := @Etale) (sigmaOpenCover D)
    intro i
    let j : ι := i
    change RingHom.Etale ((Sigma.ι D j ≫ n ≫ Z.π).appTop.hom)
    rw [hn j]
    exact HasRingHomProperty.appTop (P := @Etale) (𝟙 (D j)) inferInstance
  have := IsProjective.of_isClosedImmersion n
  have : IsSFT (n ≫ Z.π) := {}
  have : IsSFT (r ≫ Z.π) := {}
  let N : SchFT R := ⟨_, n ≫ Z.π⟩

  have hall (w : W) : Good d (r ≫ Z.π) w := by
    have : CompactSpace W := (quasiCompact_iff_compactSpace (r ≫ Z.π)).mp inferInstance
    by_contra hw
    obtain ⟨x, hx, hc'⟩ := hopen.isClosed_compl.exists_closed_singleton ⟨w,hw⟩
    apply hx
    by_cases h : r x ∈ Set.range n
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, a, rfl⟩ := sigmaPoint y
      exact ((hc i).resolves hr).1 x ⟨a, hy⟩
    · exact (good_off Z.π hr h).mpr
        (hg _ (Set.image_singleton ▸ r.isClosedMap _ hc') h)

  obtain ⟨e, sq⟩ := sigmaExceptional hn (N.prod_pb (Q R d))
    (fun i => ((hc i).resolves hr).2)
  have eπ : e ≫ r ≫ Z.π = (N.prod (Q R d)).π := by
    rw [← sq.w_assoc]
    exact (N.fst _).over
  exact ⟨{
    W := ⟨_, r ≫ Z.π⟩
    N := N
    Q := Q R d
    projW := (inferInstance : IsProjective (r ≫ Z.π))
    projN := (inferInstance : IsProjective (n ≫ Z.π))
    projQ := inferInstance
    smoothW := Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun w => (hall w).1
    smoothN := (inferInstance : Smooth (n ≫ Z.π))
    smoothQ := inferInstance
    dimW := fun w => (hall w).2
    dimN := Scheme.Hom.rdim_of_etale (n ≫ Z.π)
    dimQ := fun x => by rw [← (quad_smooth x).2, Nat.add_sub_cancel]
    iQ := iq R d
    cutQ := cut_quad ..
    equation := equation_quad R d
    split := sigma_split _ hn
    e := ⟨e,eπ⟩
    n := ⟨n,rfl⟩
    r := ⟨r,rfl⟩
    res_pb := sq
    res_exc := (show IsProperExcision n r from ⟨inferInstance, inferInstance, blow_excision hr⟩)
  }⟩

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

public theorem NodeResolution.assemblyStep : NodeResolution where
  resolve σ hs Z _ d localModel := by
    have := IsProjective.isProper Z.π
    obtain ⟨ι, _, n, _, hc, hg⟩ := Node.centers (Z := Z) (d := d) (Node.strict σ hs)
      (by
        intro a ha
        obtain ⟨x, rfl⟩ := Node.closedLift σ hs Z a ha
        exact localModel x)
    obtain ⟨W, r, hr⟩ := n.ker.exists_isBlowup
    have := IsProjective.isQuasiProjective Z.π
    have := hr.isProjective n.ker.fg Z.π
    have := hr.isProjective_comp n.ker.fg Z.π
    have := IsProjective.isProper r
    apply Node.assemble Z d n hc hg r hr
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨h, he⟩
    exact (h.eventually.and h.eventually_rdim).mono fun _ hy => ⟨hy.1, hy.2.trans he⟩

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil
