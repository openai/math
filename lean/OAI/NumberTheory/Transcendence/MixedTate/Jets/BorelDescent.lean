module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.BorelCurve
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.BorelSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalField
public import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity
public import Mathlib.RingTheory.Algebraic.Cardinality
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Descent to qbar and proof of Borel

Start on an affine chart with étale coordinates. After base change,
`complex` gives a rational solution near some point.
Use a linear functional for the descent, analytic continuation (in the
form `dense_hol_preimage`) for propagation,
and extension of rational maps for the final step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Borel

open Filter Topology

open Analytic CategoryTheory Limits AlgebraicGeometry

variable {ι : Type} [Finite ι] {X : Var}

abbrev k := ↥qbar
abbrev inc := algebraMap k ℂ

private def Algebraic (f : pts X → CP ι) : Prop :=
  ∃ g : X.X ⟶ PSpace ι, ∀ x : pts X, g.pt x.1 = f x

section prop
open Scheme.pt

variable [Smooth X.π] [ConnectedSpace (pts X)] {V : Scheme.{0}}

/-- Propagate equality to the full open. -/
private theorem propagate (f : pts X → CP ι) (hf : ∀ x, HolAt f x)
    (j : V ⟶ X.X) [IsOpenImmersion j] (g : V ⟶ PSpace ι)
    (y : (j ≫ X.π).An kemb)
    (hy : ∀ᶠ z in 𝓝 y, f (j.an rfl z) = g.pt z.1) :
    ∀ z, f (j.an rfl z) = g.pt z.1 := by
  -- Test the analytic graph against a Zariski open:
  -- "lies over V, but not on the graph of g".
  let i := prod.lift (𝟙 V) g
  let u := prod.map j (𝟙 (PSpace ι))
  have : IsOpenImmersion u := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_prod_fst_with_id j _) inferInstance
  have : IsClosedImmersion (i ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i prod.fst
  let W := u '' (Set.range i)ᶜ
  have hw : IsOpen W :=
    u.isOpenEmbedding.isOpenMap _ i.isClosedEmbedding.isClosed_range.isOpen_compl
  have graph (s : V.pt ℂ) (t : (PSpace ι).pt ℂ) :
      (prodPair s t).support ∈ Set.range i ↔ t = g.pt s := by
    change prodPair s t ∈ support ⁻¹' Set.range i ↔ _
    rw [← i.range_pt_support]
    constructor
    · rintro ⟨a, ha⟩
      have hs := fst_prodPair s t
      have ht := snd_prodPair s t
      rw [← ha, ← pt_comp, prod.lift_fst, pt_id] at hs
      rw [← ha, ← pt_comp, prod.lift_snd, hs] at ht
      exact ht.symm
    · rintro rfl
      refine ⟨s, ?_⟩
      rw [← prodPair_eq (i.pt s), ← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd, pt_id]
  have bad (s : V.pt ℂ) (t : (PSpace ι).pt ℂ) :
      (prodPair (j.pt s) t).support ∈ W ↔ t ≠ g.pt s := by
    have h : u.pt (prodPair s t) = prodPair (j.pt s) t := by
      rw [← prodPair_eq (u.pt _), ← pt_comp, ← pt_comp, prod.map_fst, prod.map_snd,
        pt_comp, pt_comp, fst_prodPair, snd_prodPair, pt_id]
    rw [← h, support_pt, u.isOpenEmbedding.injective.mem_set_image]
    exact not_congr (graph s t)
  let p := fun x : pts X => prodPair x.1 (f x)
  have hp : ∀ x, HolAt p x := fun x =>
    (holPair _).comp (regAt_subtype_val.prodMk (hf x))
  intro z
  by_contra hz
  have den := dense_hol_preimage hp hw ⟨j.an rfl z, (bad _ _).mpr hz⟩
  have hm := mem_closure_iff_frequently.mp (den (j.an rfl y))
  rw [← (j.holIsoAt_an rfl y).map_nhds_eq, frequently_map] at hm
  obtain ⟨a, ha, he⟩ := (hm.and_eventually hy).exists
  exact (bad a.1 _).mp ha he

private theorem algebraic_of_open [ExtendContinuous]
    (f : pts X → CP ι) (hf : ∀ x, HolAt f x)
    (j : V ⟶ X.X) [IsOpenImmersion j] (g : V ⟶ PSpace ι)
    (y : (j ≫ X.π).An kemb)
    (hy : ∀ᶠ z in 𝓝 y, f (j.an rfl z) = g.pt z.1) :
    Algebraic f := by
  have := X.irreducibleSpace_of_complex kemb
  have dense : DenseRange j :=
    j.isOpenEmbedding.isOpen_range.dense ⟨_, y.1.support, rfl⟩
  have := IsProjective.isQuasiProjective (PSpace.rel ι (Sp k)).π
  let v : V ⟶ (PSpace.rel ι (Sp k)).X := prod.lift (j ≫ X.π) g
  have w : v ≫ (PSpace.rel ι (Sp k)).π = j ≫ X.π := prod.lift_fst ..
  let h := PSpace.relPtLift kemb ∘ f
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x =>
    ((holRel _ _).comp (hf x)).continuousAt
  have he (z) : v.an w z = h (j.an rfl z) := by
    apply PSpace.relPt_injective
    unfold h
    rw [Function.comp_apply, PSpace.relPt_lift, propagate f hf j g y hy z]
    change Scheme.Hom.pt prod.snd (Scheme.Hom.pt (prod.lift (j ≫ X.π) g) _) = _
    rw [← pt_comp, prod.lift_snd]
  obtain ⟨q, wq, hq, -⟩ := ExtendContinuous.exists_morphism inc h hc j dense v w he
  refine ⟨q ≫ PSpace.relSnd _ _, fun x => ?_⟩
  rw [pt_comp]
  change PSpace.relPt (q.an wq x) = _
  rw [hq]
  exact PSpace.relPt_lift ..

end prop

open PSpace

section
variable [Smooth X.π] [ConnectedSpace (pts X)] [ExtendContinuous]
    (f : pts X → CP ι) (hf : ∀ x, HolAt f x)
    {U : Scheme.{0}} (j : U ⟶ X.X) [IsOpenImmersion j]
include hf

private theorem algebraic_of_tuple (a : ι → Γ(U, ⊤)) (y : (j ≫ X.π).An kemb)
    (ha : ∀ᶠ z in 𝓝 y, Rep (f (j.an rfl z)) (fun i => val z.1 (a i))) :
    Algebraic f := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (CP.rep_ne_zero ha.self_of_nhds)
  let D := U.unitOpen (raw U (a i))
  have hm : y.1.support ∈ D := by
    refine (U.toSpecΓ.regAt_spCoord _ _).mem_unitOpen.mpr ?_
    apply isUnit_of_map_unit y.1.evalOs
    exact isUnit_iff_ne_zero.mpr hi
  let b (r) := D.ι.rawMap (raw U (a r))
  have hb : (1 : (D : Scheme).Line).Generates b := by
    refine ⟨fun r => ?_, fun z => ⟨i, ?_⟩⟩
    · intro z
      apply Scheme.RegAt.line
      exact Scheme.RegAt.map D.ι z (U.toSpecΓ.regAt_spCoord (a r) _)
    · dsimp only [b]
      rw [Scheme.Hom.rawMap_apply]
      exact (Scheme.isUnit_of_mem_unitOpen z.2).map _
  obtain ⟨g, hg⟩ := exists_hom hb
  have w : D.ι ≫ j ≫ X.π = (D.ι ≫ j) ≫ X.π := (Category.assoc ..).symm
  obtain ⟨x, rfl⟩ := (openRange D.ι w y).mpr ⟨⟨_, hm⟩, rfl⟩
  apply algebraic_of_open f hf (D.ι ≫ j) g x
  filter_upwards [(D.ι.holIsoAt_an w x).holAt.continuousAt.eventually ha] with z hz
  have e : (D.ι ≫ j).an rfl z = j.an rfl (D.ι.an w z) :=
    Subtype.ext (Scheme.pt.pt_comp ..)
  rw [e]
  apply hz.unique
  simpa only [b, ← Scheme.pt.eval_pt] using! hg.rep z.1
private theorem algebraic_of_span
    (hd : Dense {x | Arith x ∧ ArithCP (f x)})
    {n : ℕ} (u : Fin n → ι → Γ(U, ⊤)) (c : Fin n → ℂ) (x : (j ≫ X.π).An kemb)
    (hu : ∀ᶠ y in 𝓝 x,
      Rep (f (j.an rfl y)) (fun i => ∑ r, c r * val y.1 (u r i))) :
    Algebraic f := by
  -- Arithmetic density.
  let S : Set ((j ≫ X.π).An kemb) :=
    (j.an rfl) ⁻¹' {y | Arith y ∧ ArithCP (f y)}
  have den : Dense S := hd.preimage (j.isOpenEmbedding_an rfl).isOpenMap
  have val_mem (y) (hy : y ∈ S) (a) : val y.1 a ∈ qbar := by
    obtain ⟨b, hb⟩ := j.rawMap_surjective (raw _ a)
    change y.1.eval (raw _ a) ∈ qbar
    rw [← hb, ← Scheme.pt.eval_pt]
    exact (arith_iff_eval (j.an rfl y)).mp hy.1 b
  let G (y : (j ≫ X.π).An kemb) i := ∑ r, c r * val y.1 (u r i)
  change ∀ᶠ y in 𝓝 x, Rep (f (j.an rfl y)) (G y) at hu
  obtain ⟨y, hy, hr⟩ :=
    ((mem_closure_iff_frequently.mp (den x)).and_eventually hu.eventually_nhds).exists
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (CP.rep_ne_zero hr.self_of_nhds)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hi
  let L := (Algebra.linearMap k ℂ).comp l
  have hL : L (G y i) ≠ 0 := (map_ne_zero inc).mpr hl
  have Lmul {a} (ha : a ∈ qbar) (z : ℂ) : L (a * z) = a * L z :=
    L.map_smul (⟨a, ha⟩ : k) z
  let a (i) := ∑ r, scalar (j ≫ X.π) (l (c r)) * u r i
  let g (z : (j ≫ X.π).An kemb) i := val z.1 (a i)
  have desc (z) (hz : z ∈ S) (i) : g z i = L (G z i) := by
    simp only [g, a, G, map_sum, map_mul, val_scalar (σ := inc) z]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm (c r), Lmul (val_mem z hz _)]
    exact mul_comm _ _
  have ar (z) (hz : z ∈ S) (hr : Rep (f (j.an rfl z)) (G z)) (hn : g z ≠ 0) :
      Rep (f (j.an rfl z)) (g z) := by
    obtain ⟨v, hv, hm⟩ := hz.2
    refine rep_of_collinear hv hn (fun r s => ?_)
    rw [desc z hz, desc z hz, ← Lmul (hm _), ← Lmul (hm _), hv.cross hr]
  have cont (s : Γ(U, ⊤)) : Continuous (fun z : (j ≫ X.π).An kemb => val z.1 s) :=
    (continuous_iff_continuousAt.mpr fun _ => (val_hol _ _).continuousAt).comp
      continuous_subtype_val
  have hn : g y ≠ 0 := Function.ne_iff.mpr ⟨i, by rw [desc y hy]; exact hL⟩
  have hcg : Continuous g := continuous_pi fun _ => cont _
  have near := hr.and (hcg.continuousAt.eventually_ne hn)
  apply algebraic_of_tuple f hf j a y
  filter_upwards [near.eventually_nhds] with z hz
  refine rep_of_collinear hz.self_of_nhds.1 hz.self_of_nhds.2 (fun r s => ?_)
  have hG (r) : Continuous (fun w => G w r) := continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (cont _)
  have hc : IsClosed {w | G w r * g w s = G w s * g w r} :=
    isClosed_eq ((hG r).mul (cont _)) ((hG s).mul (cont _))
  refine hc.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.mp (den z)).and_eventually hz).mono ?_) tendsto_id
  rintro w ⟨hw, hr, hn⟩
  exact hr.cross (ar w hw hr hn) r s

end

section basechange

private theorem countableΓ {U : Scheme.{0}} [IsAffine U]
    (π : U ⟶ Sp k) [LocallyOfFiniteType π] : Countable Γ(U, ⊤) := by
  let := π.appTop.hom.toAlgebra
  have : Countable k := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
  have : Countable Γ(Sp k, ⊤) := Sp.global.surjective.countable
  have h : Algebra.FiniteType Γ(Sp k, ⊤) Γ(U, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (f := π) inferInstance
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have : Countable (MvPolynomial (Fin n) Γ(Sp k, ⊤)) :=
    AddMonoidAlgebra.coeffEquiv.injective.countable
  exact hp.countable

private theorem span_pushout {A B C D : CommRingCat.{0}}
    {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} (h : IsPushout f g u v)
    (σ : ℂ ≃+* C) :
    letI := (v.hom.comp σ.toRingHom).toAlgebra
    ∀ t, t ∈ Submodule.span ℂ (Set.range fun a : ι → B => fun i => u (a i)) := by
  let := (v.hom.comp σ.toRingHom).toAlgebra
  let s := Set.range u
  let T := Algebra.adjoin ℂ s
  let l := CommRingCat.ofHom (u.hom.codRestrict T
    fun x => Algebra.subset_adjoin (Set.mem_range_self x))
  let r := CommRingCat.ofHom (v.hom.codRestrict T
    fun x => by obtain ⟨z, rfl⟩ := σ.surjective x; exact T.algebraMap_mem z)
  have e : f ≫ l = g ≫ r :=
    ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (ConcreteCategory.congr_hom h.w x)
  let i := CommRingCat.ofHom T.val.toRingHom
  have hi : h.desc l r e ≫ i = 𝟙 D := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, Category.comp_id]; rfl
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]; rfl
  have he : (Submonoid.closure s : Set D) = s :=
    congrArg (↑· : Submonoid D → Set D) (Submonoid.closure_eq u.hom.range.toSubmonoid)
  have hs (x : D) : x ∈ Submodule.span ℂ s := by
    rw [← he, ← Algebra.adjoin_eq_span]
    have eq : ((h.desc l r e x : T) : D) = x := ConcreteCategory.congr_hom hi x
    exact eq ▸ (h.desc l r e x).property
  intro t
  classical
  cases nonempty_fintype ι
  rw [← Finset.univ_sum_single t]
  refine Submodule.sum_mem _ fun j _ => ?_
  generalize t j = x
  induction hs x using Submodule.span_induction with
  | mem x h =>
    obtain ⟨b, rfl⟩ := h
    exact Submodule.subset_span ⟨Pi.single j b, by
      ext i; by_cases e : i = j <;> simp [e]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [Pi.single_smul]; exact Submodule.smul_mem _ c ha
private theorem algebraic_of_chart
    [Smooth X.π] [ConnectedSpace (pts X)]
    [Resolution] [AlgebraizeMap] [ExtendContinuous]
    (f : pts X → CP ι) (hf : ∀ x, HolAt f x) (hp : LimitTest f)
    (hd : Dense {x | Arith x ∧ ArithCP (f x)})
    {d : Type} [Fintype d] {U : Scheme.{0}} [IsAffine U]
    (j : U ⟶ X.X) [IsOpenImmersion j] (x : (j ≫ X.π).An kemb)
    (a : U ⟶ 𝔸(d; Sp k)) [Etale a]
    (w : a ≫ 𝔸(d; Sp k) ↘ Sp k = j ≫ X.π) :
    Algebraic f := by
  let b := AffineSpace.map d (Sp.map inc)
  let p := pullback.fst a b
  let q := pullback.snd a b
  let π := q ≫ aff d
  have pb : IsPullback p π (j ≫ X.π) (Sp.map inc) := by
    rw [← w]
    exact (IsPullback.of_hasPullback a b).paste_vert (AffineSpace.isPullback_map _)
  have e : (Sp.map inc).pt base = kemb := by
    simp [base, kemb, inc]
  let E := pb.anHomeomorph e
  have h (z) : HolAt (j.an rfl ∘ E) z :=
    (j.regAt_an _ _).comp (pb.regAt_anHomeomorph e z)
  have := countableΓ (j ≫ X.π)
  let u (s : ι → Γ(U, ⊤)) (i) := p.appTop (s i)
  obtain ⟨n, t, c, z, hz⟩ :=
    complex π (E.symm x) q rfl (f ∘ j.an rfl ∘ E) (fun y => (hf _).comp (h y))
      (hp.comp h) u (span_pushout (isPushout_appTop_of_isPullback pb) Sp.global)
  apply algebraic_of_span f hf j hd t c (E z)
  rw [← E.map_nhds_eq, eventually_map]
  filter_upwards [hz] with y hy
  simp only [u, val_app] at hy
  exact hy

end basechange

theorem assemblyStep [Resolution] [AlgebraizeMap] [ExtendContinuous] : Borel := by
  constructor
  intro ι _ X _ _ f hf hp hd
  obtain ⟨x⟩ := (inferInstance : Nonempty (pts X))
  obtain ⟨U, hx, a, ha, he⟩ := (X.π.smoothAt x.1.support).exists_affineSpace
  let y : U := ⟨_, hx⟩
  obtain ⟨R, g, hg, ⟨t, ht⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset
      (show y ∈ (⊤ : (U : Scheme).Opens) from trivial)
  let j := g ≫ U.ι
  have hmem : x ∈ Set.range (j.an rfl) := (openRange j rfl x).mpr
    ⟨t, by change U.ι (g t) = _; rw [ht]; rfl⟩
  obtain ⟨z, -⟩ := hmem
  exact algebraic_of_chart f hf hp hd j z (g ≫ a) (by
    rw [Category.assoc, he, ← Category.assoc])

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Borel
