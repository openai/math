module

public import Mathlib.AlgebraicGeometry.Normalization
public import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Deep.PBC.Factor
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral

/-!
# Special fibers of normalizations of the projective line

Normalize the projective line over a strictly local ring in any geometric
point. We prove two properties of the special fiber:
* it is connected;
* it has a binary affine cover on which both charts and the overlap are
  absolutely integrally closed, with locally constant functions on the
  overlap decomposing as sums.

Here we apply our Laurent algebra. This will be the key calculation for
proper base change.

To isolate dependencies we take as an input here that domain extensions
integral over the base are local.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

variable {Y Z : Scheme.{0}} {R : Type} [CommRing R]

/-- Restriction of sections. -/
@[expose] public def res {V U : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

@[expose] public def AICCover (p : ℕ) (Z : Scheme.{0}) : Prop :=
  ∃ U V : Z.Opens, U ⊔ V = ⊤ ∧
    IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧
    IsAIC Γ(Z, U) ∧ IsAIC Γ(Z, V) ∧ IsAIC Γ(Z, U ⊓ V) ∧
    Decomposable p (res (inf_le_left : U ⊓ V ≤ U)) (res inf_le_right)

/-! ## Sections as algebras over the base ring -/

variable {U V : Y.Opens}

def coeffs (s : Y ⟶ Sp R) (U : Y.Opens) : R →+* Γ(Y, U) :=
  (s.appLE ⊤ U le_top).hom.comp Sp.global.toRingHom

theorem coeffs_top (s : Y ⟶ Sp R) : coeffs s ⊤ = Sp.adj s := by
  rw [coeffs, Scheme.Hom.appLE_top]; rfl

theorem coeffs_res (s : Y ⟶ Sp R) (h : V ≤ U) (r : R) :
    res h (coeffs s U r) = coeffs s V r :=
  ConcreteCategory.congr_hom (s.appLE_map (U := ⊤) le_top (homOfLE h).op) (Sp.global r)

theorem coeffs_comp (g : Z ⟶ Y) (s : Y ⟶ Sp R) {W : Z.Opens} (h : W ≤ g ⁻¹ᵁ U) (r : R) :
    coeffs (g ≫ s) W r = g.appLE U W h (coeffs s U r) :=
  ConcreteCategory.congr_hom (g.appLE_comp_appLE s ⊤ U W le_top h).symm (Sp.global r)

abbrev alg (s : Y ⟶ Sp R) (U : Y.Opens) := (coeffs s U).toAlgebra

/-- Restriction as an algebra map. -/
def restr (s : Y ⟶ Sp R) (h : V ≤ U) :
    letI := alg s U
    letI := alg s V
    Γ(Y, U) →ₐ[R] Γ(Y, V) := by
  letI := alg s U
  letI := alg s V
  exact { res h with commutes' := coeffs_res s h }

/-! ## The pair of charts -/

section Pair

open ProjectiveLine

/-- Evaluate a polynomial over R on the ratio. -/
def poly (R : Type) [CommRing R] (i : Fin 2) : Polynomial R →+*
    Γ(ProjectiveLine (Sp R), chart (Sp R) i) :=
  Polynomial.eval₂RingHom (coeffs (π (Sp R)) _) (ratio (Sp R) i)

private theorem appLE_iso (g : Z ⟶ Y) [IsOpenImmersion g] (h : U ≤ g.opensRange)
    {W : Z.Opens} (e : W = g ⁻¹ᵁ U) :
    IsIso (g.appLE U W e.le) := by
  subst W
  rw [Scheme.Hom.appLE_eq_app]
  exact g.isIso_app U h

theorem poly_surj (i : Fin 2) : Function.Surjective (poly R i) := by
  let u := (ofPoly R i).appLE _ _ (lands_ofPoly R i)
  have : IsIso u :=
    appLE_iso _ (opensRange_ofPoly R i).ge (top_le_iff.mp (lands_ofPoly R i)).symm
  have hu (r : R) : u.hom (coeffs (π (Sp R)) (chart (Sp R) i) r) =
      Sp.global (Polynomial.C r) := by
    rw [← Sp.adj_map, ← ofPoly_π R i, ← coeffs_top,
      coeffs_comp _ _ (lands_ofPoly R i)]
  have e : u.hom.comp (poly R i) = Sp.global.toRingHom := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · rw [poly, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact hu r
    · rw [poly, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact coord_ofPoly R i
  intro x
  obtain ⟨p, hp⟩ := Sp.global.surjective (u x)
  exact ⟨p, (ConcreteCategory.bijective_of_isIso u).1
    ((DFunLike.congr_fun e p).trans hp)⟩

variable (f : Y ⟶ ProjectiveLine (Sp R))

/-- Standard pair of opens in Y. -/
abbrev D (i : Fin 2) : Y.Opens := f ⁻¹ᵁ chart (Sp R) i

def t (i : Fin 2) : Γ(Y, D f i) := f.app _ (ratio (Sp R) i)

theorem cover : D f 0 ⊔ D f 1 = ⊤ := by
  rw [D, D, ← Scheme.Hom.preimage_sup, chart_zero_sup_one]
  rfl

theorem affine [IsIntegralHom f] (i) : IsAffineOpen (D f i) :=
  (isAffineOpen_chart _ i).preimage _

theorem poly_integral [IsIntegralHom f] (i : Fin 2) :
    letI := alg (f ≫ π (Sp R)) (D f i)
    (Polynomial.aeval (R := R) (t f i)).toRingHom.IsIntegral := by
  let := alg (f ≫ π (Sp R)) (D f i)
  have eqn : (Polynomial.aeval (R := R) (t f i)).toRingHom =
      (f.app _).hom.comp (poly R i) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · change Polynomial.aeval (t f i) (Polynomial.C r) = _
      rw [Polynomial.aeval_C, RingHom.comp_apply, poly, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Scheme.Hom.app_eq_appLE]
      exact coeffs_comp f (π (Sp R)) le_rfl r
    · change Polynomial.aeval (R := R) (t f i) Polynomial.X = _
      rw [Polynomial.aeval_X, RingHom.comp_apply, poly, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
      rfl
  rw [eqn]
  exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ (poly_surj i))
    (IsIntegralHom.isIntegral_app f _ (isAffineOpen_chart ..))

theorem basic {i j} (hij : i ≠ j) :
    Y.basicOpen (t f i) = D f i ⊓ D f j := by
  rw [t, ← f.preimage_basicOpen, basicOpen_ratio _ hij, Scheme.Hom.preimage_inf]

theorem affine_inf [IsIntegralHom f] :
    IsAffineOpen (D f 0 ⊓ D f 1) := by
  rw [← basic f zero_ne_one]
  exact (affine f 0).basicOpen _

theorem localization [IsIntegralHom f] {i : Fin 2}
    (e : U = Y.basicOpen (t f i)) (h : U ≤ D f i) :
    letI := (res h).toAlgebra
    IsLocalization.Away (t f i) Γ(Y, U) := by
  subst U
  exact (affine f i).isLocalization_basicOpen (t f i)

theorem lands {i} (h : U ≤ D f i) : Lands (U.ι ≫ f) i :=
  fun x _ => h x.property

theorem coord {i} (h : U ≤ D f i) :
    (lands f h).coord = U.topIso.inv (res h (t f i)) := by
  have e : res h (t f i) = f.appLE _ _ h (ratio _ i) := rfl
  rw [e, Lands.coord, U.topIso_inv_eq_appLE]
  exact ConcreteCategory.congr_hom (U.ι.appLE_comp_appLE f _ U ⊤ h _).symm _

theorem unit {i j} (hij : i ≠ j) (hi : U ≤ D f i) (hj : U ≤ D f j) :
    res hi (t f i) * res hj (t f j) = 1 := by
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  rw [map_mul, map_one, ← coord, ← coord]
  exact coord_mul_coord _ _ hij

def IsPair (s : Y ⟶ Sp R) (U V : Y.Opens) : Prop :=
  letI := alg s U
  letI := alg s V
  letI := alg s (U ⊓ V)
  Laurent.Pair (restr s (inf_le_left : U ⊓ V ≤ U)) (restr s inf_le_right)

theorem pair [IsIntegralHom f] :
    IsPair (f ≫ π _) (D f 0) (D f 1) :=
  letI := alg (f ≫ π _) (D f 0 ⊓ D f 1)
  letI := alg (f ≫ π _) (D f 0)
  letI := alg (f ≫ π _) (D f 1)
  Laurent.Pair.of_localization (a := t f 0) (b := t f 1)
    (localization f (basic f zero_ne_one).symm inf_le_left)
    (localization f ((basic f one_ne_zero).trans (inf_comm ..)).symm inf_le_right)
    (unit f zero_ne_one inf_le_left inf_le_right)
    (poly_integral f 0)

end Pair

variable [HenselianLocalRing R]

section Fiber

variable {s : Y ⟶ Sp R} {g : Z ⟶ Y} {u : Z ⟶ Sp (ResidueField R)}
  (sq : IsPullback g u s (Sp.map (residue R)))

include sq

theorem closed : IsClosedImmersion g :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (residue R)) residue_surjective)

/-- Factorization into the closed fiber tested on global sections. -/
theorem lift_fiber {T : Scheme.{0}} (x : T ⟶ Y)
    (h : ∀ r ∈ maximalIdeal R, Sp.adj (x ≫ s) r = 0) :
    ∃ l, l ≫ g = x := by
  let k : ResidueField R →+* Γ(T, ⊤) := Ideal.Quotient.lift _ _ h
  let a := Sp.adj.symm k
  have e : x ≫ s = a ≫ Sp.map (residue R) := by
    apply Sp.adj.injective
    ext r
    rw [Sp.adj_comp_map, show Sp.adj a = k from Sp.adj.apply_symm_apply _]
    rfl
  exact ⟨sq.lift x a e, sq.lift_fst ..⟩

theorem kernel_test (hU : IsAffineOpen U)
    {z : Γ(Y, U)} (hz : g.app U z = 0)
    {A : Type} [CommRing A] (v : Γ(Y, U) →+* A)
    (hv : ∀ r ∈ maximalIdeal R, v (coeffs s U r) = 0) :
    v z = 0 := by
  let f : Γ(Y, U) ⟶ Γ(Sp A, ⊤) :=
    CommRingCat.ofHom v ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv
  obtain ⟨x, hx, he⟩ := hU.exists_appLE f
  have h : ∀ r ∈ maximalIdeal R, Sp.adj (x ≫ s) r = 0 := by
    intro r hr
    rw [← coeffs_top, coeffs_comp _ _ hx, he]
    change Sp.global (v _) = _
    rw [hv r hr, map_zero]
  obtain ⟨l, rfl⟩ := lift_fiber sq x h
  apply Sp.global.injective
  rw [map_zero, ← show (l ≫ g).appLE _ _ hx z = Sp.global (v z) by rw [he]; rfl,
    ← l.appLE_comp_appLE g U (g ⁻¹ᵁ U) ⊤ le_rfl hx, CommRingCat.comp_apply,
    Scheme.Hom.appLE_eq_app, hz, map_zero]

theorem reduction (hU : IsAffineOpen U) :
    letI := alg s U
    Laurent.Reduction R (g.app U).hom := by
  let := alg s U
  have := closed sq
  refine ⟨g.app_surjective U hU, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.mp
      (kernel_test sq hU hz _ (fun _ hr =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)))
  · suffices Laurent.ideal R Γ(Y, U) ≤ RingHom.ker (g.app U).hom from this hz
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change g.app U (coeffs s U r) = 0
    rw [Scheme.Hom.app_eq_appLE, ← coeffs_comp, sq.w,
      ← coeffs_res _ (show g ⁻¹ᵁ U ≤ ⊤ from le_top), coeffs_top,
      Sp.adj_comp_map, (residue_eq_zero_iff _).mpr hr, map_zero, map_zero]

omit sq in
theorem res_app (g : Z ⟶ Y) (h : V ≤ U) (x : Γ(Y, U)) :
    res (g.preimage_mono h) (g.app U x) = g.app V (res h x) :=
  ConcreteCategory.congr_hom (g.naturality (homOfLE h).op).symm x

theorem diagram (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) :
    letI := alg s U
    letI := alg s V
    letI := alg s (U ⊓ V)
    Laurent.Diagram (restr s inf_le_left) (restr s inf_le_right)
      (res (g.preimage_mono inf_le_left)) (res (g.preimage_mono inf_le_right))
      (g.app U).hom (g.app V).hom (g.app (U ⊓ V)).hom :=
  letI := alg s U
  letI := alg s V
  letI := alg s (U ⊓ V)
  ⟨reduction sq hU, reduction sq hV, reduction sq hUV,
    res_app g inf_le_left, res_app g inf_le_right⟩

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V))
  (hpair : IsPair s U V) (hcov : U ⊔ V = ⊤)

omit sq in
theorem cov_fiber : U ⊔ V = ⊤ → g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by
  intro h
  rw [← Scheme.Hom.preimage_sup, h]
  rfl

omit sq in
theorem res_comp {W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(Y, U)) :
    res h' (res h x) = res (h'.trans h) x :=
  ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h).op (homOfLE h').op).symm x

open SchemeIdempotent

include hU hV hUV hpair hcov

/-- An idempotent lifts (as a section, not necessarily idempotent). -/
theorem lift_idempotent {e : Γ(Z, ⊤)} (he : IsIdempotentElem e) :
    ∃ x, g.appTop x = e := by
  let := alg s U
  let := alg s V
  let := alg s (U ⊓ V)
  obtain ⟨a, b, ha, hb, hab⟩ := (diagram sq hU hV hUV).lift hpair
    (he.map (res (le_top : g ⁻¹ᵁ U ≤ ⊤)))
    (he.map (res (le_top : g ⁻¹ᵁ V ≤ ⊤)))
    (by rw [res_comp, res_comp])
  obtain ⟨x, hx, hx'⟩ := glue hcov hab
  refine ⟨x, section_ext (cov_fiber (g := g) hcov) ?_ ?_⟩
  · exact (res_app g le_top x).trans ((congrArg (g.app U) hx).trans ha)
  · exact (res_app g le_top x).trans ((congrArg (g.app V) hx').trans hb)

theorem preconnected [IsLocalRing Γ(Y, ⊤)] : PreconnectedSpace Z := by
  rw [preconnected_iff]
  intro e he
  obtain ⟨x, hx⟩ := lift_idempotent sq hU hV hUV hpair hcov he
  change g.appTop.hom x = e at hx
  rcases isUnit_or_isUnit_one_sub_self x with h | h
  · right
    have : IsUnit e := hx ▸ h.map g.appTop.hom
    exact this.mul_left_cancel (by rw [he.eq, mul_one])
  · left
    have : IsUnit (1 - e) := by
      simpa [hx] using h.map g.appTop.hom
    exact this.mul_left_cancel (by rw [sub_mul, one_mul, he.eq, sub_self, mul_zero])

theorem cover_fiber (p : ℕ) [Fact p.Prime] [AlgebraicGeometry.IsIntegral Y]
    (hy : ∀ W, IsAIC Γ(Y, W)) : AICCover p Z := by
  have := closed sq
  have ha {W} (hw : IsAffineOpen W) : IsAIC Γ(Z, g ⁻¹ᵁ W) :=
    letI := alg s W
    (hy W).of_surjective _ (reduction sq hw).surj
  refine ⟨_, _, cov_fiber (g := g) hcov, hU.preimage _, hV.preimage _, hUV.preimage g,
    ha hU, ha hV, ha hUV, ?_⟩
  let := alg s U
  let := alg s V
  let := alg s (U ⊓ V)
  cases isEmpty_or_nonempty (U ⊓ V : Y.Opens) with
  | inr _ =>
    exact (diagram sq hU hV hUV).decomposable p hpair (hy _) (hy _)
  | inl h =>
    have : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V = ⊥ := le_bot_iff.mp
      (fun x hx => isEmptyElim (α := (U ⊓ V : Y.Opens)) ⟨g x, hx⟩)
    have : Subsingleton Γ(Z, g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) := by rw [this]; infer_instance
    exact fun _ => ⟨0, 0, fun P => isEmptyElim P⟩

omit hU hV hUV hpair hcov in
theorem nonempty [Nonempty Y] [UniversallyClosed s] : Nonempty Z := by
  have : closedPoint R ∈ Set.range s :=
    (specializes_closedPoint (s (Classical.ofNonempty))).mem_closed
      s.isClosedMap.isClosed_range (Set.mem_range_self _)
  obtain ⟨y, hy⟩ := this
  have e : s y = Sp.map (residue R) (closedPoint (ResidueField R)) :=
    hy.trans (comap_closedPoint (residue R)).symm
  obtain ⟨z, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e
  exact ⟨sq.isoPullback.inv z⟩

end Fiber

open ProjectiveLine

variable (hloc : ∀ (T : Type) [CommRing T] [IsDomain T] (b : R →+* T),
  b.IsIntegral → IsLocalRing T)

include hloc in
omit [HenselianLocalRing R] in
theorem local_sections [AlgebraicGeometry.IsIntegral Y]
    (s : Y ⟶ Sp R) [UniversallyClosed s] : IsLocalRing Γ(Y, ⊤) :=
  hloc _ _ (RingHom.IsIntegral.trans Sp.global.toRingHom s.appTop.hom
    (RingHom.isIntegral_of_surjective _ Sp.global.surjective)
    (isIntegral_appTop_of_universallyClosed s))

include hloc in
public theorem special (p : ℕ) [Fact p.Prime] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ ProjectiveLine (Sp R)) [IsIntegralHom f]
    (hy : ∀ W, IsAIC Γ(Y, W))
    {g : Z ⟶ Y} {u : Z ⟶ Sp (ResidueField R)}
    (sq : IsPullback g u (f ≫ π _) (Sp.map (residue R))) :
    ConnectedSpace Z ∧ AICCover p Z := by
  have := local_sections hloc (f ≫ π _)
  have := preconnected sq (affine f 0) (affine f 1) (affine_inf f) (pair f) (cover f)
  exact ⟨⟨nonempty sq⟩,
    cover_fiber sq (affine f 0) (affine f 1) (affine_inf f) (pair f) (cover f) p hy⟩

variable {K : Type} [Field K] [IsAlgClosed K]

theorem aic_field (U : (Sp K).Opens) : IsAIC Γ(Sp K, U) := by
  rcases isEmpty_or_nonempty U with h|⟨⟨x⟩⟩
  · rw [show U = ⊥ from le_bot_iff.mp (fun x hx => isEmptyElim (α := U) ⟨x, hx⟩)]
    exact fun _ _ _ => ⟨0, Subsingleton.elim ..⟩
  · rw [show U = ⊤ from top_le_iff.mp (fun y _ => Subsingleton.elim x.val y ▸ x.property)]
    exact ((IsAIC.iff_isAlgClosed K).mpr ‹_›).of_surjective
      Sp.global.toRingHom Sp.global.surjective

public theorem aic_normalization (f : Sp K ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (W : f.normalization.Opens) : IsAIC Γ(f.normalization, W) :=
  letI := (f.toNormalization.app W).hom.toAlgebra
  have := (IntegralLLP.toNormalization f).ic_app W
  IsAIC.of_isIntegrallyClosedIn (aic_field (f.toNormalization ⁻¹ᵁ W))

include hloc in
/-- Normalize in an arbitrary geometric point. Every closed fiber over the
center has connected underlying space, and the AIC-cover property. -/
public theorem special_normalization (p : ℕ) [Fact p.Prime]
    (x : Sp K ⟶ ProjectiveLine (Sp R))
    {g : Z ⟶ x.normalization} {u : Z ⟶ Sp (ResidueField R)}
    (sq : IsPullback g u (x.fromNormalization ≫ π _) (Sp.map (residue R))) :
    ConnectedSpace Z ∧ AICCover p Z :=
  special hloc p x.fromNormalization (aic_normalization x) sq

/-! ## Binary induction for the acyclicity calculation

To establish a restriction-stable property on an affine AIC open or on the
two-chart cover, it suffices that it hold locally and can be glued on binary
covers with AIC intersection and decomposable locally constant functions.
-/

variable {p : ℕ} {L : Y.Opens}

@[expose] public def AffineAIC (U : Y.Opens) : Prop :=
  IsAffineOpen U ∧ IsAIC Γ(Y, U)

public theorem AffineAIC.stalk (h : AffineAIC U) (x : Y) (hx : x ∈ U) :
    IsAIC (Y.presheaf.stalk x) := by
  let := (Y.presheaf.germ U x hx).hom.toAlgebra
  let p := (h.1.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (Y.presheaf.stalk x) p :=
    h.1.isLocalization_stalk ⟨x, hx⟩
  exact h.2.localization p.primeCompl _

@[expose] public def GoodPair (p : ℕ) (U V : Y.Opens) : Prop :=
  AffineAIC U ∧ AffineAIC V ∧ AffineAIC (U ⊓ V) ∧
    Decomposable p (res (inf_le_left : U ⊓ V ≤ U)) (res inf_le_right)

theorem toSpec_res (h : V ≤ U) (x : (V : Scheme)) :
    U.toSpecΓ (Y.homOfLE h x) =
      PrimeSpectrum.comap (res h) (V.toSpecΓ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map]
  rfl

public theorem GoodPair.split (h : GoodPair p U V)
    (c : LocallyConstant ((U ⊓ V : Y.Opens) : Scheme) (ZMod p)) :
    ∃ (a : LocallyConstant (U : Scheme) (ZMod p))
      (b : LocallyConstant (V : Scheme) (ZMod p)), ∀ x,
      c x = a (Y.homOfLE inf_le_left x) + b (Y.homOfLE inf_le_right x) := by
  have hw := h.2.2.1.1
  obtain ⟨a, b, e⟩ := h.2.2.2
    (c.comap ⟨_, hw.isoSpec.inv.continuous⟩)
  refine ⟨a.comap ⟨_, U.toSpecΓ.continuous⟩, b.comap ⟨_, V.toSpecΓ.continuous⟩,
    fun x => ?_⟩
  change _ = a (U.toSpecΓ _) + b (V.toSpecΓ _)
  rw [toSpec_res, toSpec_res]
  have hx : hw.isoSpec.inv ((U ⊓ V).toSpecΓ x) = x := by
    rw [← hw.isoSpec_hom, ← Scheme.Hom.comp_apply, hw.isoSpec.hom_inv_id]
    rfl
  exact (congrArg c hx.symm).trans (e ((U ⊓ V).toSpecΓ x))

abbrev algRes (h : U ≤ L) := (res h).toAlgebra

theorem tower (h : U ≤ L) (h' : V ≤ U) :
    letI := algRes h
    letI := algRes h'
    letI := algRes (h'.trans h)
    IsScalarTower Γ(Y, L) Γ(Y, U) Γ(Y, V) := by
  let := algRes h
  let := algRes h'
  let := algRes (h'.trans h)
  exact .of_algebraMap_eq (fun x => (res_comp h h' x).symm)

theorem loc (h : IsAffineOpen U) {x : Γ(Y, U)} (e : Y.basicOpen x = V) (hv : V ≤ U) :
    letI := algRes hv
    IsLocalization.Away x Γ(Y, V) := by
  subst V
  exact h.isLocalization_basicOpen x

theorem aff_basic (h : AffineAIC L) (x : Γ(Y, L)) : AffineAIC (Y.basicOpen x) := by
  let := algRes (Y.basicOpen_le x)
  have : IsLocalization.Away x Γ(Y, Y.basicOpen x) := h.1.isLocalization_basicOpen x
  exact ⟨h.1.basicOpen x, h.2.localization (Submonoid.powers x) _⟩

variable [Fact p.Prime]

theorem good_basic (h : AffineAIC L) {x y : Γ(Y, L)} (hxy : IsCoprime x y) :
    GoodPair p (Y.basicOpen x) (Y.basicOpen y) := by
  refine ⟨aff_basic h x, aff_basic h y, ?_, ?_⟩
  · rw [← Y.basicOpen_mul]
    exact aff_basic h _
  · let a := Y.basicOpen_le x
    let b := Y.basicOpen_le y
    let W := Y.basicOpen x ⊓ Y.basicOpen y
    let := algRes a
    let := algRes b
    let := algRes (inf_le_left : W ≤ Y.basicOpen x)
    let := algRes (inf_le_right : W ≤ Y.basicOpen y)
    let := algRes (inf_le_left.trans a : W ≤ L)
    exact @IsAIC.decompose _ _ _ _ _ _ _ _ p _ _ _ _ _ _
      (tower a inf_le_left) (tower b inf_le_right) x y
      (h.1.isLocalization_basicOpen x) (h.1.isLocalization_basicOpen y)
      (loc (h.1.basicOpen x) (Y.basicOpen_res y _) inf_le_left)
      (loc (h.1.basicOpen y) ((Y.basicOpen_res x _).trans (inf_comm ..)) inf_le_right)
      h.2 hxy

/-- Hypotheses of binary induction. -/
public structure Induction (p : ℕ) (L : Y.Opens) (P : Y.Opens → Prop) : Prop where
  bot : P ⊥
  mono : ∀ {U V}, U ≤ V → P V → P U
  loc : ∀ x ∈ L, ∃ U : Y.Opens, x ∈ U ∧ P U
  sup : ∀ {U V}, GoodPair p U V → U ⊔ V ≤ L → P U → P V → P (U ⊔ V)

namespace Induction

variable {P : Y.Opens → Prop}

theorem add_basic (h : Induction p L P)
    (ha : AffineAIC U) (hu : U ≤ L) {x y : Γ(Y, U)}
    (hx : P (Y.basicOpen x)) (hy : P (Y.basicOpen y)) :
    P (Y.basicOpen (x + y)) := by
  let V := Y.basicOpen (x + y)
  have hv : V ≤ U := Y.basicOpen_le _
  have he : IsUnit (res hv x + res hv y) := by
    rw [← map_add]
    let := algRes hv
    have : IsLocalization.Away (x + y) Γ(Y, V) := ha.1.isLocalization_basicOpen _
    exact IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, V)) _
  obtain ⟨a, hae⟩ := he.exists_left_inv
  have cop : IsCoprime (res hv x) (res hv y) := ⟨a, a, by rwa [← mul_add]⟩
  have good : GoodPair p (V ⊓ Y.basicOpen x) (V ⊓ Y.basicOpen y) := by
    rw [← Y.basicOpen_res x (homOfLE hv).op, ← Y.basicOpen_res y (homOfLE hv).op]
    exact good_basic (aff_basic ha _) cop
  have e : V ⊓ Y.basicOpen x ⊔ V ⊓ Y.basicOpen y = V := by
    rw [← inf_sup_left, inf_eq_left]
    exact Y.basicOpen_add_le x y
  change P V
  rw [← e]
  exact h.sup good (by rw [e]; exact hv.trans hu)
    (h.mono inf_le_right hx) (h.mono inf_le_right hy)

public theorem run (h : Induction p L P)
    (ha : AffineAIC U) (hu : U ≤ L) : P U := by
  let I : Ideal Γ(Y, U) :=
    { carrier := {x | P (Y.basicOpen x)}
      zero_mem' := by
        change P (Y.basicOpen (0 : Γ(Y, U)))
        rw [Y.basicOpen_zero]
        exact h.bot
      add_mem' := h.add_basic ha hu
      smul_mem' := by
        intro r x hx
        change P (Y.basicOpen (r * x))
        rw [Y.basicOpen_mul]
        exact h.mono inf_le_right hx }
  have : I = ⊤ := by
    rw [← Ideal.span_eq I, ← ha.1.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨V, hv, hv'⟩ := h.loc x (hu hx)
    obtain ⟨r, hr, hr'⟩ := ha.1.exists_basicOpen_le ⟨x, hv⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, h.mono hr hv'⟩, hr'⟩
  rw [← Y.basicOpen_one (U := U)]
  exact (show 1 ∈ I by rw [this]; trivial)

end Induction

omit [Fact p.Prime] in
public theorem AICCover.exists_good (h : AICCover p Y) :
    ∃ U V : Y.Opens, U ⊔ V = ⊤ ∧ GoodPair p U V := by
  obtain ⟨U, V, e, a, b, c, a', b', c', hd⟩ := h
  exact ⟨U, V, e, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, hd⟩

omit [Fact p.Prime] in
public theorem AICCover.stalk (h : AICCover p Y) (x : Y) :
    IsAIC (Y.presheaf.stalk x) := by
  obtain ⟨U, V, e, a, b, _⟩ := h.exists_good
  rcases show x ∈ U ⊔ V by rw [e]; trivial with hx|hx
  · exact a.stalk x hx
  · exact b.stalk x hx

public theorem AICCover.induction {P : Y.Opens → Prop}
    (h : AICCover p Y) (i : Induction p ⊤ P) : P ⊤ := by
  obtain ⟨U, V, e, g⟩ := h.exists_good
  rw [← e]
  exact i.sup g le_top (i.run g.1 le_top) (i.run g.2.1 le_top)

end OAI.NumberTheory.Transcendence.Deep.PBC
