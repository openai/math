module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.TraceSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTMonodromy
public import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPath
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse

/-! # Finite traces for smooth proper families

Input: `FT.Finitude`; and Artin comparison, smooth proper and
étale finiteness inputs as below (`ArtinKit`, `EtCellPBC`, `SmoothGeneric`).

First treat a cell of smooth proper families over an affine base. Use
étale path transport on mod ℓ^n cohomology, hence also on ℓ-adic cohomology.
Over a complex fiber this is a strict tower (the integral comparison
argument). Thus after killing the finite mod ℓ action, silent paths act
trivially: inductively, if a subgroup acts trivially on reductions of the
limit to level n, changes at level n+1 are additive characters. This proves
the control condition of the monodromy theorem, which gives finite
characteristic polynomials over the fixed points in a p-adic field.
These control the desired traces by transport.

Taking connected affine charts now handles arbitrary bases in
`FamilyTraces`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

open Cell Deep Site Arith.Local

attribute [local irreducible] Cell.Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {p : ℕ} [Fact p.Prime]

section
variable {T : Scheme.{0}} {z : T.GeomPt} (hz : Mon.QuietAt z p)
include hz

lemma lin_zero {D : Type*} [AddCommGroup D] [Module (ZMod p) D] (f : EtPath z z → D)
    (hc : IsLocallyConstant f) (add : ∀ g h, f (g.trans h) = f g + f h) (g) : f g = 0 := by
  let b := Module.Free.chooseBasis (ZMod p) D
  apply b.repr.injective
  ext i
  rw [map_zero]
  exact hz ((b.coord i) ∘ f) (hc.comp _) (by intro a b; simp [add]) g

lemma char_zero {M : Type*} [AddCommGroup M] (f : EtPath z z → M)
    (hc : IsLocallyConstant f) (add : ∀ g h, f (g.trans h) = f g + f h)
    (kill : ∀ g, p • f g = 0) (g) : f g = 0 := by
  let D := (nsmulAddMonoidHom p : M →+ M).ker
  let w (k) : D := ⟨f k, kill k⟩
  let : Module (ZMod p) D :=
    AddCommGroup.zmodModule (fun x ↦ Subtype.ext x.property)
  suffices w g = 0 from congrArg Subtype.val this
  exact lin_zero hz w (IsLocallyConstant.desc w Subtype.val hc Subtype.val_injective)
    (fun a b => Subtype.ext (add a b)) g

lemma lim_triv {A : ATower p} (strict : A.Strict)
    (t : EtPath z z → (A.Lim ≃ₗ[ℤ_[p]] A.Lim))
    (trans : ∀ g h v, t (g.trans h) v = t h (t g v))
    (cont : ∀ v n, IsLocallyConstant fun g ↦ t g v n)
    (base : ∀ g v, t g v 1 = v 1) :
    ∀ g v, t g v = v := by
  intro g v
  apply ATower.Lim.ext
  intro n
  apply sub_eq_zero.mp
  induction n generalizing g with
  | zero => simpa using A.kill 0 (t g v 0 - v 0)
  | succ n ih =>
    let π := A.proj (n+1)
    have van (b : A.Lim) : π (p^(n+1) • b) = 0 := by
      rw [map_nsmul]; exact A.kill _ _
    refine char_zero hz (fun k ↦ π (t k v) - π v) ((cont v (n+1)).comp (· - π v)) ?_ ?_ g
    · intro k h
      obtain ⟨a,ha⟩ := strict n (t k v - v) (ih k)
      obtain ⟨b,hb⟩ := strict 1 (t h a - a) (by simp [base])
      have eq : π (t h (t k v - v) - (t k v - v)) = 0 := by
        rw [← ha, map_nsmul, ← smul_sub, ← hb, ← mul_smul, ← pow_add]
        exact van _
      rw [map_sub, map_sub, map_sub, map_sub] at eq
      rw [trans]
      rw [← sub_eq_zero.mp eq, sub_add_sub_cancel]
    · intro k
      obtain ⟨a,ha⟩ := strict n (t k v - v) (ih k)
      rw [← map_sub, ← ha, ← map_nsmul, ← mul_smul, ← pow_succ']
      exact van _

end

variable [EtCellPBC.{0}]

namespace Based

variable {X : Scheme.{0}} {A : Cell (SFT X)} {i : ℤ}
    (h : A.AdicReady p i) {x : X.GeomPt} (l : A.Leg x)
    (s : ∀ y, EtPath x y)

def route {a b : X.GeomPt} (g : EtPath a b) : EtPath x x := (s a).trans (g.trans (s b).symm)

omit [EtCellPBC] in
lemma route_trans {a b c} (g : EtPath a b) (k : EtPath b c) :
    route s (g.trans k) = (route s g).trans (route s k) := by
  simp only [route, FPath.trans_assoc]
  rw [← FPath.trans_assoc (s b).symm, FPath.symm_trans, FPath.refl_trans]

def rep : Mon X (l.cell.ET p i ≃ₗ[ℚ_[p]] l.cell.ET p i) where
  tr g := h.trET l l (route s g)
  trans g k := LinearEquiv.ext fun v => by rw [route_trans]; exact h.trET_trans l l l _ _ v

include h

lemma controlled (strict : (l.cell.etTower p i).Strict) :
    Mon.Controlled ((rep h l s).loop x) p := by
  have hc : Continuous (route s (a := x) (b := x)) :=
    FPath.continuous_trans.comp (continuous_const.prodMk
      (FPath.continuous_trans.comp (continuous_id.prodMk continuous_const)))
  have h1 := h.ready 1
  have := h1.finite l
  let d : EtPath x x →* (_ ≃ₗ[ZMod (p^1)] _) := {
    toFun := fun g ↦ h1.trHet l l (route s g)
    map_one' := by simp [route,FPath.one_def]; rfl
    map_mul' := by intro g k; rw [FPath.mul_def, route_trans, h1.trHet_trans l l]; rfl }
  refine ⟨_, inferInstance, Finite.of_injective _ (DFunLike.coe_injective), d,
    (h1.locallyConstant_trHet l l).comp_continuous hc, ?_⟩
  intro T z hz u cont hu g
  have lim := lim_triv hz strict (fun k ↦ h.trETZ l l (route s (u k)))
    (by
      intro a b v
      rw [← FPath.mul_def, map_mul, FPath.mul_def, route_trans]
      exact h.trETZ_trans l l l _ _ v)
    (fun v n => (((h.ready n).locallyConstant_trHet l l).comp_continuous
      (hc.comp cont)).comp (fun f => f (v n)))
    (fun k v => DFunLike.congr_fun (hu k) (v 1)) g
  refine LinearEquiv.ext fun a => ?_
  change h.trET l l (route s (u g)) a = a
  obtain ⟨q,b,rfl⟩ := (l.cell.etTower p i).exists_smul_toRat a
  rw [map_smul, h.trET_toRat, lim]

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    {σ : k →+* k} {τ : K →+* K}

/-- Conjugacy invariance along an embedding. -/
lemma compare (y : Fix X σ) (z : Fix X τ) (e : EtEmbedding y.point z.point)
    (he : τ.comp e.hom = e.hom.comp σ) (m : A.Leg y.point) :
    ∃ f : m.cell.ET p i ≃ₗ[ℚ_[p]] l.cell.ET p i, ∀ a,
      (rep h l s).value z (f a) = f (h.trET m m y.iso.path a) := by
  have eq : y.iso.path.trans e.path = e.path.trans z.iso.path := by
    rw [← EtEmbedding.comp_path, ← EtEmbedding.comp_path]
    exact congrArg _ (EtEmbedding.ext he.symm)
  refine ⟨h.trET m l (e.path.trans (s _).symm), fun a => ?_⟩
  change h.trET l l (route s z.iso.path) _ = _
  rw [← h.trET_trans, ← h.trET_trans]
  congr 2
  rw [route, FPath.trans_assoc, ← FPath.trans_assoc (s _).symm, FPath.symm_trans, FPath.refl_trans,
    ← FPath.trans_assoc, ← eq, FPath.trans_assoc]

end Based

variable {X : Scheme.{0}} {A : Cell (SFT X)}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {ℓ : Nat.Primes} {i : ℤ}

lemma match_trace (h : A.AdicReady ℓ i) {x} (l : A.Leg x) (s : ∀ y, EtPath x y)
    (ι : qbar →+* Qpbar p) (σ : GK K) (g : GQp p)
    (hg : resQ ι g = (σ : GQ)) {u : Sp K ⟶ X}
    (Y : Cell (SchFT K)) {t : Along Y A u} (ht : t.IsCart) :
    ∃ z : Fix X (act g),
      LinearMap.trace _ _ (CellGal.rho Y ℓ i σ) =
        LinearMap.trace _ _ ((Based.rep h l s).value z).toLinearMap := by
  let τ := σ.val.toRingHom
  let y : Fix X τ := ⟨Sp.map (inclQbar K).toRingHom ≫ u, by
    rw [← Category.assoc]
    congr 1
    exact show Sp.map τ ≫ Sp.map (inclQbar K).toRingHom = _ from by
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext (apply_inclQbar K σ))⟩
  let j := (algebraMap (Qpbar p) ℂ_[p]).comp ι
  have eq : (act g).comp j = j.comp τ := by
    apply RingHom.ext
    intro a
    change g • (algebraMap _ ℂ_[p]) (ι a) = algebraMap _ _ (ι (σ.val a))
    rw [← hg, resQ_apply, algebraMap_gqp_apply]
  let z : Fix X (act g) := ⟨Sp.map j ≫ y.val, by
    rw [← Category.assoc, ← Sp.map_comp, eq, Sp.map_comp, Category.assoc, y.property]⟩
  let m : A.Leg y.point := ⟨CellGal.bar Y, (Y.bc _).comp t, (Y.isCart_bc _).comp ht⟩
  obtain ⟨e,he⟩ := Based.compare h l s y z ⟨j,rfl⟩ eq m
  refine ⟨z, (LinearMap.trace_conj' _ e).symm.trans (congrArg _ (LinearMap.ext fun a => ?_))⟩
  have hk : (CellGal.act Y σ).base ≫ m.arrow.base = m.arrow.base := by
    dsimp only [m, Along.comp]
    rw [Along.comp'_base, ← Category.assoc, CellGal.act, Along.IsCart.act_base]
  obtain ⟨b,rfl⟩ := e.surjective a
  change e ((CellGal.act Y σ).pullET _ _ (e.symm _)) = (Based.rep h l s).value z _
  rw [he,e.symm_apply_apply, h.trET_embedding m m y.iso (CellGal.act Y σ) hk]
  rfl

variable [ArtinKit] [SmoothGeneric]

lemma ready (π : X ⟶ Sp ℚ) [Smooth π] [PreconnectedSpace X]
    (hs : ∀ j, Smooth (A.X j).π) (hp : ∀ j, IsProper (A.X j).π)
    (x : X.GeomPt) (c : (Sp x.Ω).pt ℂ) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    A.AdicReady p i := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨fun k ↦ ?_⟩
  let n := p^k
  have proper : A.EtProper (ZMod n) :=
    ⟨hp,isOfFinAddOrder_of_finite⟩
  refine ⟨proper, proper.lisse_of_one hs ?_ i x ?_⟩
  · have nz := NeZero.ne (n : ℚ)
    simpa using (isUnit_iff_ne_zero.mpr nz).map (π.appTop.hom.comp Sp.global.toRingHom)
  · let B := A.bch x.hom
    have : Finite (B.HB c (ZMod n) i) := Module.finite_of_finite (ZMod n)
    exact Finite.of_injective _ (ArtinKit.EB B c n i).injective

variable [Finitude]

def GoodOn (A : Cell (SFT X)) (K : IntermediateField ℚ ℂ) [NumberField K]
    (ℓ : Nat.Primes) (i : ℤ) (U : Set X) : Prop :=
  ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ (ι : qbar →+* Qpbar p) (σ : GK K),
    IsGeoFrobK K ι σ →
      ∃ T : Finset ℚ_[ℓ], ∀ u : Sp K ⟶ X, (∀ x, u x ∈ U) →
        ∀ Y : Cell (SchFT K), ∀ t : Along Y A u, t.IsCart →
          LinearMap.trace _ _ (CellGal.rho Y ℓ i σ) ∈ T

lemma good_affine {R : Type} [CommRing R] {B : Cell (SFT (Sp R))}
    [ConnectedSpace (PrimeSpectrum R)] (π : Sp R ⟶ Sp ℚ) [Smooth π]
    (hs : ∀ j, Smooth (B.X j).π) (hp : ∀ j, IsProper (B.X j).π) :
    GoodOn B K ℓ i Set.univ := by
  classical
  rcases isEmpty_or_nonempty (Sp K ⟶ Sp R) with h|s
  · exact Filter.Eventually.of_forall fun _ _ _ _ => ⟨∅, fun u => isEmptyElim u⟩
  let x := Scheme.GeomPt.of (Sp.map (algebraMap K ℂ) ≫ s.some)
  let c : (Sp x.Ω).pt ℂ := Sp.pt (.id ℂ)
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  let l : B.Leg x := ⟨B.bch _, B.bc _, B.isCart_bc _⟩
  have h := ready π hs hp x c ℓ i
  have strict := (ArtinKit.integral_and_strict l.cell c ℓ i).2
  have : Finite ((l.cell.etTower ℓ i) 1) := (h.ready 1).finite l
  have := strict.finite
  have : FiniteDimensional ℚ_[ℓ] (l.cell.ET ℓ i) := by infer_instance
  let path (y) := (EtSite.path_nonempty x y).some
  filter_upwards [Mon.finite π _ ℓ (Based.controlled h l path strict)] with p hp ι σ hσ
  obtain ⟨g,hg,e⟩ := hσ
  have fin := (hp g _ (one_lt_resCard K ι) hg.2).image (fun P => -P.nextCoeff)
  refine ⟨fin.toFinset, fun u _ Y t ht => fin.mem_toFinset.mpr ?_⟩
  obtain ⟨z,hz⟩ := match_trace h l path ι σ g e Y ht
  refine ⟨_, Set.mem_range_self z, ?_⟩
  rw [hz, LinearMap.trace_eq_matrix_trace _ (Module.finBasis ..),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

omit [EtCellPBC] [ArtinKit] [SmoothGeneric] [Finitude] in
lemma has_chart [AlgebraicGeometry.IsNoetherian X] (x : X) :
    ∃ (R : Type) (_ : CommRing R) (_ : ConnectedSpace (PrimeSpectrum R))
      (f : Sp R ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f := by
  let I := {Z ∈ irreducibleComponents X | x ∉ Z}
  have h : I.Finite := finite_irreducibleComponents_of_isNoetherian.subset (fun _ h => h.1)
  let U : X.Opens := ⟨(⋃ Z ∈ I, Z)ᶜ, (h.isClosed_biUnion
    (fun Z e => isClosed_of_mem_irreducibleComponents Z e.1)).isOpen_compl⟩
  have hx : x ∈ U := by
    intro e
    obtain ⟨Z,hZ,hm⟩ := Set.mem_iUnion₂.mp e
    exact hZ.2 hm
  obtain ⟨R,f,hf,⟨a,ha⟩,hU⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have conn : ConnectedSpace (Spec R) := by
    refine connectedSpace_iff_univ.mpr
      ⟨⟨a,trivial⟩,isPreconnected_of_forall a fun b _ => ?_⟩
    refine ⟨f ⁻¹' irreducibleComponent (f b), Set.subset_univ _, ?_, mem_irreducibleComponent,
      (isIrreducible_irreducibleComponent.2.preimage f.isOpenEmbedding).isPreconnected⟩
    rw [Set.mem_preimage, ha]
    by_contra e
    exact hU ⟨b,rfl⟩ (Set.mem_iUnion₂.mpr
      ⟨_,⟨irreducibleComponent_mem_irreducibleComponents _,e⟩,mem_irreducibleComponent⟩)
  exact ⟨R,_,conn,f,hf,a,ha⟩

lemma good [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ Sp ℚ) [Smooth π]
    (hs : ∀ j, Smooth (A.X j).π) (hp : ∀ j, IsProper (A.X j).π) :
    GoodOn A K ℓ i Set.univ := by
  classical
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun _ _ _ _ =>
      ⟨∅,fun _ hu => (hu default).elim⟩
  · intro U V h hV
    filter_upwards [hV] with p hv ι σ e
    obtain ⟨T,hT⟩ := hv ι σ e
    exact ⟨T, fun u hu => hT u (fun x => h (hu x))⟩
  · intro U V hU hV
    filter_upwards [hU,hV] with p hu hv ι σ e
    obtain ⟨T,hT⟩ := hu ι σ e
    obtain ⟨S,hS⟩ := hv ι σ e
    refine ⟨T ∪ S, fun u h Y t ht => ?_⟩
    rcases h default with hx|hx
    · exact Finset.mem_union_left _ (hT u (fun x => Subsingleton.elim default x ▸ hx) Y t ht)
    · exact Finset.mem_union_right _ (hS u (fun x => Subsingleton.elim default x ▸ hx) Y t ht)
  intro x _
  obtain ⟨R,_,_,f,hf,hx⟩ := has_chart x
  refine ⟨Set.range f, mem_nhdsWithin_of_mem_nhds
    (f.isOpenEmbedding.isOpen_range.mem_nhds hx), ?_⟩
  have step : GoodOn (A.bch f) K ℓ i Set.univ :=
    good_affine (f ≫ π)
      (fun j => MorphismProperty.of_isPullback ((A.X j).cart f).pb (hs j))
      (fun j => MorphismProperty.of_isPullback ((A.X j).cart f).pb (hp j))
  filter_upwards [step] with p hp ι σ e
  obtain ⟨T,hT⟩ := hp ι σ e
  refine ⟨T,fun u hu Y t ht => ?_⟩
  have lift := IsOpenImmersion.lift_fac f u (Set.range_subset_iff.mpr hu)
  exact hT _ (fun _ => trivial) Y _ ((A.isCart_bc f).isCart_lift ht _ lift)

theorem assemblyStep : FamilyTraces := by
  constructor
  intro K _ S _ X _ _ ℓ m
  let i := Sp.map (algebraMap ℚ K)
  have : Algebra.Etale ℚ K := .mk (Algebra.FormallyEtale.of_isSeparable _ _)
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  have : Etale i := EtSite.sp_etale
  have := LocallyOfFiniteType.isLocallyNoetherian S.π
  have := (quasiCompact_iff_compactSpace S.π).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian S.X := .mk
  have h : GoodOn (single X) K ℓ m Set.univ :=
    good (S.π ≫ i) (fun _ => inferInstanceAs (Smooth X.π))
      (fun _ => inferInstanceAs (IsProper X.π))
  filter_upwards [h] with p hp ι σ e
  obtain ⟨T,hT⟩ := hp ι σ e
  exact ⟨T,fun s _ Y c => hT s (fun _ => trivial) _ _ (Along.isCart_singleCart c)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
