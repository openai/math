module

public import OAI.NumberTheory.Transcendence.Geo.RET.Universal
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Finite RET: the line step

Over a smooth integral base we know RET on affine opens, and
consider a finite covering of an open in the line over the base.

Take the geometric generic fiber, and an algebraic finite étale
cover trivializing every n-sheeted cover there (at all embeddings).
Spread, including a marked point, over a generic finite étale extension.
Use RET on this new base, extending a lift along the marked point to
the generic fibers and then everywhere.

Thus on a dense open the original covering is dominated by an
algebraic finite étale cover. This closes the induction.
-/

noncomputable section

open AlgebraicGeometry SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Analytic

variable {R : Type} [CommRing R] {F : Type} [Field F]
  {k : Type} [Field k] {s : (Sp k).pt ℂ}

private lemma exists_generic_point [Countable k] [IsAlgClosed k] [Connectivity]
    (X : SchFT k) [Smooth X.π] [IrreducibleSpace X.X] (s : (Sp k).pt ℂ) :
    ∃ x : X.pt s, x.val.support = genericPoint X.X := by
  have := X.π.firstCountableTopology
  have := HasBump.locallyCompactSpace (X.pt s)
  have := (Connectivity.conn_iff X s).mpr inferInstance
  exact (generic_support_large (f := fun x : X.pt s => x.val)
    (fun _ => regAt_id.subtype_val)
    (fun _ => genericPoint_specializes _)
    (fun _ ho hg => X.dense_complex_pt_open s ho (ho.dense ⟨_, hg⟩))).1.dense.nonempty

private lemma lift_generic [IsDomain R] [Algebra R F] [Module.IsTorsionFree R F]
    [Algebra.IsAlgebraic R F]
    (b : (Sp R).pt ℂ) (hb : b.support = genericPoint (Sp R)) :
    ∃ t, (Sp.map (algebraMap R F)).pt t = b := by
  have hi : Function.Injective b.toRingHom := by
    rw [RingHom.injective_iff_ker_eq_bot, ← Sp.support_asIdeal_field, hb]
    exact congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R))
  let := b.toRingHom.toAlgebra
  have : Module.IsTorsionFree R ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let σ : F →ₐ[R] ℂ := IsAlgClosed.lift
  refine ⟨Sp.pt σ.toRingHom, ?_⟩
  rw [Sp.map_pt, Sp.toRingHom_pt, show σ.toRingHom.comp _ = b.toRingHom from
    RingHom.ext σ.commutes, Sp.pt_toRingHom]

open Universal

/-- A pointed relative finite étale cover, over a suitable new base,
with universal trivialization property on generics. -/
private def HasFamilies {B : Scheme} (V : SFT B) : Prop :=
  ∀ n : ℕ, ∃ (S J : Scheme) (i : S ⟶ B) (g : J ⟶ S) (u : J ⟶ B)
    (D : SFT J) (q : D ⟶ V.baseChange u) (_ : SFT.base J ⟶ D)
    (_ : IrreducibleSpace J),
    IsAffine S ∧ IsOpenImmersion i ∧ IsFinite g ∧ Etale g ∧ g ≫ i = u ∧
    IsFinite q.hom ∧ Etale q.hom ∧
    ∀ b : J.pt ℂ, b.support = genericPoint J →
      ConnectedSpace (D.pt b) ∧
      Trivializes n ((V.cart u).pt ∘ q.pt (s := b))

section

variable {K : Type} [Field K] [Algebra R K] [Algebra R F] [Algebra K F]
  [IsScalarTower R K F] [IsFractionRing R K] [Algebra.IsAlgebraic K F]

variable [Connectivity] [FreeLine] [Cover.RET] [Spread.BasicFacts.{0}]

include K in
private lemma families_of_algClosed [CharZero K] [IsNoetherianRing R] [IsDomain R]
    [Module.IsTorsionFree R F] [Algebra.IsAlgebraic R F] [IsAlgClosed F]
    (ι : F →+* ℂ)
    {V : SFT (Sp R)} [Nonempty V.X] [Smooth V.π]
    (j : V ⟶ Params Unit R) [IsOpenImmersion j.hom] :
    HasFamilies V := by
  intro n
  let v := Sp.map (algebraMap R F)
  have hi : Function.Injective (algebraMap R F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance
  have : Nonempty (V.baseChange v).X := nonempty_baseChange_of_injective _ _ hi
  let j' := (V.cart v).liftMap (Params.cart Unit _) j
  have : IsOpenImmersion j'.hom := MorphismProperty.of_isPullback
    ((V.cart v).comm_liftMap _ j).pb inferInstance
  obtain ⟨C, p, hc, hp, he, h⟩ := universal ι n j'
  obtain ⟨x, -⟩ := exists_ratPt_mem (X := C) Set.univ_nonempty isOpen_univ.isLocallyClosed
  obtain ⟨A, S, g, i, D, q, a, -, hS, hg, hg', ho, hw, hq, hq', hqa, ⟨l⟩⟩ :=
    Spread.spread_marked K V C p (C.ratEquiv x)
  let u := Sp.map (algebraMap R A)
  refine ⟨S, Sp A, i, g, u, D, q, l, inferInstance, hS, ho, hg, hg', hw, hq, hq', ?_⟩
  intro b hb
  have : Algebra.IsAlgebraic A F := ⟨fun z =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) z).extendScalars (fun _ _ heq =>
      hi (congrArg Subtype.val heq))⟩
  obtain ⟨t, ht⟩ := lift_generic (F := F) b hb
  let e : C.pt t ≃ₜ D.pt b := a.pb.anHomeomorph ht
  have := (Connectivity.conn_iff C t).mpr hc
  refine ⟨e.surjective.connectedSpace e.continuous, ?_⟩
  have hv : v.pt t = u.pt b := by
    rw [← ht, ← Scheme.pt.pt_comp]
    dsimp only [u, v]
    rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  let m : (V.baseChange v).pt t ≃ₜ V.pt (u.pt b) :=
    (V.cart v).pb.anHomeomorph hv
  have eq : (V.cart u).pt ∘ q.pt (s := b) = (m ∘ p.pt) ∘ e.symm := by
    refine funext fun z => ?_
    obtain ⟨c, rfl⟩ := e.surjective z
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    refine Subtype.ext ?_
    change (V.cart _).hom.pt (q.hom.pt (a.hom.pt c.val)) =
      (V.cart _).hom.pt (p.hom.pt c.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hqa, Scheme.pt.pt_comp]
  rw [eq]
  intro X _ _ M _ f hf hn r hr
  exact (h t hf hn (hr.comp m.continuous)).comp e.symm.continuous

end

private lemma families [Connectivity] [FreeLine] [Cover.RET] [Spread.BasicFacts.{0}]
    [IsNoetherianRing R] [IsDomain R]
    (b : (Sp R).pt ℂ) (hb : b.support = genericPoint (Sp R))
    {V : SFT (Sp R)} [Nonempty V.X] [Smooth V.π]
    (j : V ⟶ Params Unit R) [IsOpenImmersion j.hom] :
    HasFamilies V := by
  have : CharZero R := b.toRingHom.charZero
  let K := FractionRing R
  let F := AlgebraicClosure K
  have := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have : Module.IsTorsionFree R F := .trans K
  have : Algebra.IsAlgebraic R F := .trans _ K _
  obtain ⟨t, -⟩ := lift_generic (F := F) b hb
  exact families_of_algClosed (K := K) t.toRingHom j

section

private abbrev total (B : SchFT k) (V : SFT B.X) : SchFT k :=
  @post _ _ V B.π B.sft

private def proj (B : SchFT k) (V : SFT B.X) : total B V ⟶ B :=
  ⟨V.π, rfl⟩

/-- Use relative lifting on a family satisfying universal trivialization. -/
private lemma lift_family [Connectivity] [Countable k] [IsAlgClosed k]
    {B J : SchFT k} {V : SFT B.X} [Smooth V.π] (u : J ⟶ B)
    [IrreducibleSpace J.X] [Smooth J.π] (hJ : HasRET J s)
    {n : ℕ} {M : Type} [TopologicalSpace M] {f : M → (total B V).pt s}
    (hf : FinCovering f) (hs : Function.Surjective f) (hn : ∀ x, Nat.card (Pfiber f x) = n)
    {D : SFT J.X} (q : D ⟶ V.baseChange u.hom) [Etale q.hom]
    (z : base _ ⟶ D)
    (h : ∀ b : J.X.pt ℂ, b.support = genericPoint J.X →
      ConnectedSpace (D.pt b) ∧ Trivializes n ((V.cart u.hom).pt ∘ q.pt (s := b)))
    (p : total J D ⟶ total B V)
    (hp : q.hom ≫ (V.cart u.hom).hom = p.hom) :
    ∃ (Y : SchFT k) (r : Y ⟶ total J D) (l : Y.pt s → M),
      Nonempty Y.X ∧ IsFinite r.hom ∧ Etale r.hom ∧
      Continuous l ∧ ∀ y, f (l y) = p.pt (r.pt y) := by
  have := (Connectivity.conn_iff J s).mpr inferInstance
  have : Smooth (proj J D).hom := by
    change Smooth D.π
    have : Smooth (V.baseChange u.hom).π := MorphismProperty.of_isPullback
      (V.cart u.hom).pb inferInstance
    rw [← q.over]
    infer_instance
  let z' : J ⟶ total J D := ⟨z.hom, by
    change _ ≫ D.π ≫ _ = _
    rw [← Category.assoc, z.over]
    exact Category.id_comp _⟩
  refine lift_relative hJ (proj J D) z' (Hom.ext z.over) hf hs (p.continuous_pt s) ?_
  intro b hb
  obtain ⟨hc, ht⟩ := h b.val hb
  let e : Pfiber (proj J D).pt b ≃ₜ D.pt b.val := fiberAn _ _
  refine ⟨(e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace, ?_⟩
  let g : V.pt (u.hom.pt b.val) → (total B V).pt s :=
    Subtype.val ∘ (fiberAn (proj B V) (u.pt b)).symm
  have gc : Continuous g := continuous_subtype_val.comp (Homeomorph.continuous _)
  have eq : (fun t : Pfiber (proj J D).pt b => p.pt t.val) =
      (g ∘ ((V.cart u.hom).pt ∘ q.pt)) ∘ e := by
    refine funext fun t => Subtype.ext ?_
    change p.hom.pt t.val.val = (V.cart u.hom).hom.pt (q.hom.pt t.val.val)
    rw [← hp, Scheme.pt.pt_comp]
  rw [eq]
  exact (ht hf hn gc).comp e.continuous

/-- Factor through an affine open to apply the trace criterion. -/
private lemma factor_over_open {B S J : SchFT k} [IsAffine B.X] [IsAffine S.X]
    {V : SFT B.X} [IsAffine V.X] {D : SFT J.X}
    (i : S ⟶ B) (g : J ⟶ S) (u : J ⟶ B) (w : g.hom ≫ i.hom = u.hom)
    [IsOpenImmersion i.hom] [IsFinite g.hom] [Etale g.hom]
    (q : D ⟶ V.baseChange u.hom) [IsFinite q.hom] [Etale q.hom] :
    ∃ (W : SchFT k) (j : W ⟶ total B V) (r : total J D ⟶ W),
      IsAffine W.X ∧ IsOpenImmersion j.hom ∧ IsFinite r.hom ∧ Etale r.hom ∧
      q.hom ≫ (V.cart u.hom).hom = (r ≫ j).hom := by
  let a := V.cart u.hom
  let b := V.cart i.hom
  let U := V.baseChange u.hom
  let T := V.baseChange i.hom
  obtain ⟨m, hm, hm'⟩ := b.pb.exists_lift a.hom (U.π ≫ g.hom)
    (by rw [Category.assoc, w, a.over])
  have pb : IsPullback m U.π T.π g.hom :=
    .of_right (by rw [hm, w]; exact a.pb) hm' b.pb
  have : IsFinite m := MorphismProperty.of_isPullback pb.flip inferInstance
  have : Etale m := MorphismProperty.of_isPullback pb.flip inferInstance
  let j : total S T ⟶ total B V := ⟨b.hom, by
    change _ ≫ V.π ≫ _ = _
    rw [← Category.assoc, b.over, Category.assoc, i.over]⟩
  let r : total J D ⟶ total S T := ⟨q.hom ≫ m, by
    change _ ≫ (V.baseChange i.hom).π ≫ _ = _
    rw [Category.assoc, ← Category.assoc m, hm', Category.assoc, g.over,
      ← Category.assoc, q.over]⟩
  refine ⟨_, j, r, inferInstanceAs (IsAffine (Limits.pullback V.π i.hom)),
    MorphismProperty.of_isPullback b.pb.flip inferInstance,
    inferInstanceAs (IsFinite (q.hom ≫ m)), inferInstanceAs (Etale (q.hom ≫ m)), ?_⟩
  change _ = (q.hom ≫ m) ≫ b.hom
  rw [Category.assoc, hm]

private lemma of_families [Connectivity] [Countable k] [IsAlgClosed k]
    {B : SchFT k} [IsAffine B.X] [Smooth B.π]
    {V : SFT B.X} [ConnectedSpace V.X] [IsAffine V.X] [Smooth V.π]
    (hB : OpenRET B s) (hV : HasFamilies V) : HasRET (total B V) s := by
  have : Smooth (total B V).π := inferInstanceAs (Smooth (V.π ≫ B.π))
  have : ConnectedSpace (total B V).X := inferInstanceAs (ConnectedSpace V.X)
  have := (Connectivity.conn_iff (total B V) s).mpr this
  intro M _ _ f hf
  obtain ⟨n, hn⟩ : ∃ n, ∀ x, Nat.card (Pfiber f x) = n := by
    let y : (total B V).pt s := Classical.ofNonempty
    have := CManifold.lpc ((total B V).pt s)
    have : PathConnectedSpace ((total B V).pt s) := .of_locallyPathConnectedSpace
    exact ⟨_, fun x => Nat.card_congr ((Covering.action hf.covering).act
      (.mk (PathConnectedSpace.somePath x y)))⟩
  obtain ⟨S, J, i, g, u, D, q, z, hir, ha, ho, hg, hg', w, hq, hq', h⟩ := hV n
  have := B.sft
  have : IsSFT i := .mk
  have : IsSFT g := .mk
  have : Etale u := by rw [← w]; infer_instance
  have : IsSFT u := by rw [← w]; infer_instance
  let S' : SchFT k := ⟨S, i ≫ B.π⟩
  let J' : SchFT k := ⟨J, u ≫ B.π⟩
  let i' : S' ⟶ B := ⟨i, rfl⟩
  let g' : J' ⟶ S' := ⟨g, by
    change _ ≫ i ≫ _ = _
    rw [← Category.assoc, w]⟩
  let u' : J' ⟶ B := ⟨u, rfl⟩
  have : IsAffine S'.X := ha
  have : IrreducibleSpace J'.X := hir
  have : Nonempty S'.X := ⟨g'.hom Classical.ofNonempty⟩
  have : Smooth J'.π := inferInstanceAs (Smooth (u ≫ B.π))
  have : IsOpenImmersion i'.hom := ho
  have : IsFinite g'.hom := hg
  have : Etale g'.hom := hg'
  have hJ : HasRET J' s := HasRET.of_projection (hB S' i') (𝟙 J') g'
  obtain ⟨W, j, r, hW, hj, hr, hr', eq⟩ := factor_over_open i' g' u' w q
  obtain ⟨Y, t, l, hY, ht, ht', lc, lw⟩ :=
    lift_family u' hJ hf hf.surjective hn q z h _ eq
  have : IsFinite (t ≫ r).hom := inferInstanceAs (IsFinite (t.hom ≫ r.hom))
  have : Etale (t ≫ r).hom := inferInstanceAs (Etale (t.hom ≫ r.hom))
  exact algebraizesCover_of_domination hf j (t ≫ r) lc
    (fun y => by rw [lw, pt_comp, pt_comp])

end

private lemma lineStep [Connectivity] [Spread.BasicFacts.{0}] [FreeLine] [Cover.RET]
    [IsAlgClosed k] [Countable k] (s : (Sp k).pt ℂ) : LineStep s := by
  intro ι _ ih V i _ _ _
  let B := Params ι k
  let R := MvPolynomial ι k
  have : Smooth B.π := by infer_instance
  have : IsAffine B.X := inferInstanceAs (IsAffine (Sp R))
  have : IrreducibleSpace B.X := inferInstanceAs (IrreducibleSpace (Sp R))
  have : Smooth V.π := by
    rw [← i.over]
    infer_instance
  have : IrreducibleSpace (Params Unit R).X :=
    inferInstanceAs (IrreducibleSpace (Sp (MvPolynomial Unit R)))
  have : PreirreducibleSpace V.X := i.hom.isOpenEmbedding.preirreducibleSpace
  have : IrreducibleSpace V.X := .mk inferInstance
  obtain ⟨x, hx⟩ := exists_generic_point B s
  intro _ _ _ f
  exact of_families ih (families (R := R) x.val hx i) f

public theorem FiniteRET.assemblyStep [Connectivity] [Spread.BasicFacts.{0}]
    [FreeLine] [Cover.RET] : FiniteRET where
  algebraize f hc hf := of_lineStep (lineStep _) _ f ⟨hc, hf⟩

end OAI.NumberTheory.Transcendence.Analytic
