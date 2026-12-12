module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison

/-!
# Algebraic de Rham bundles and filtration projectors

The de Rham bundle and the quotients by the Hodge filtration are projective.
Base change compares the algebraic weight filtration with the weight
filtration on fibers. Constant rank gives algebraic projectors in a frame.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Groups Cell Geo Module Matrix LogFam FiberRank

namespace FiberRank

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

lemma injective_of_isBaseChange_of_flat {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : A →+* ℂ} (inj : Function.Injective σ) {f : M → V}
    (bc : IsBC σ f) [Module.Flat A M] : Function.Injective f := by
  let := σ.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr inj
  intro a b h
  apply Module.Flat.tensorProduct_mk_injective A M ℂ
  apply bc.equiv.injective
  simpa only [TensorProduct.mk_apply, IsBC.equiv_apply] using h

lemma mem_of_mem_spanMap_of_flat_quotient {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : A →+* ℂ} (inj : Function.Injective σ) {f : M →ₛₗ[σ] V}
    (bc : IsBC σ f) (U : Submodule A M) [Module.Flat A (M ⧸ U)]
    {m : M} (hm : f m ∈ U.spanMap f) : m ∈ U := by
  let := σ.toAlgebra
  have qt := IsBC.tensor A ℂ (M ⧸ U)
  let g := bc.lift (qt.linearMap.comp U.mkQ)
  have h : U.spanMap f ≤ g.ker :=
    Submodule.spanMap_le_iff_le_comap.mpr fun v hv => by
      change g (f v) = 0
      have e : U.mkQ v = 0 := by simpa
      simp only [g, IsBC.lift_apply, LinearMap.comp_apply, e, map_zero]
  have : U.mkQ m = 0 := injective_of_isBaseChange_of_flat inj qt (by
    have e : g (f m) = 0 := h hm
    simpa [g] using e)
  simpa using this

lemma exists_projector_of_projective_quotient (U : Submodule A M) [Projective A (M ⧸ U)] :
    ∃ p : M →ₗ[A] M, p.range = U ∧ p.comp p = p := by
  obtain ⟨s,h⟩ := projective_lifting_property U.mkQ LinearMap.id U.mkQ_surjective
  let p := LinearMap.id - s.comp U.mkQ
  have mem (m) : p m ∈ U := by
    rw [← U.ker_mkQ, LinearMap.mem_ker]
    change U.mkQ (m - s (U.mkQ m)) = 0
    rw [map_sub, ← LinearMap.comp_apply, h]
    exact sub_self _
  have fix (m) (hm : m ∈ U) : p m = m := by
    change m - s (U.mkQ m) = _
    rw [show U.mkQ m = 0 by simpa, map_zero, sub_zero]
  exact ⟨p, le_antisymm (by rintro _ ⟨_,rfl⟩; exact mem _) (fun m hm => ⟨_,fix m hm⟩),
    LinearMap.ext fun m => fix _ (mem _)⟩

lemma finrank_eq_of_linearEquiv {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (S : Submodule ℂ V) (T : Submodule ℂ W)
    (h : ∀ v, v ∈ S ↔ e v ∈ T) :
    finrank ℂ S = finrank ℂ T := by
  refine (e.ofSubmodules S T ?_).finrank_eq
  ext w
  rw [Submodule.mem_map_equiv, h, e.apply_symm_apply]

end FiberRank

/-- Vertical pullback commutes with the period map. -/
public lemma periodN_pullN_vertical {A : Type} [CommRing A] [Geo.Comparison] {i : ℤ}
    {X Z : Cell (SchFT A)} (f : Z ⟶ X) (s : A →+* ℂ) (v : X.HN i) :
    Z.periodN s i (pullN i f v) = pullB (Sp.pt s) ℂ i f (X.periodN s i v) := by
  have clean {S : Scheme.{0}} {P Q : Cell (SFT S)} (g : P ⟶ Q) (x : S.pt ℂ)
      {u : S ⟶ S} (e : 𝟙 S = u) (h : u.pt x = x) :
      ((Along.vert g).cast e).pullB ℂ i h = pullB x ℂ i g := by
    subst u
    exact Along.pullB_vert ℂ i x g
  rw [← Along.pullN_vert]
  exact (Along.periodN_pullN (RingHom.comp_id s) _ _).trans (by rw [clean])

namespace CohomologyFamily

variable {ι n : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
  (X : CohomologyFamily B)

@[expose] public def algebraicWeight (w : ℤ) : Submodule B.R X.HN := (pullN X.d (X.cut_proj w)).range

@[expose] public def hodgeWeightIntersection (p w : ℤ) : Submodule B.R X.HN :=
  ((X.high w).Fdr p).map (pullN X.d (X.cut_proj w))

section

variable [Mixed] [EvalFacts]

omit [Mixed] in
public lemma finite_deRham : Module.Finite B.R X.HN := CohomologyBaseChange.finite .all X.good X.d

lemma uniform_deRhamDimension : Uniform B X.HN := (CohomologyBaseChange.full X.good X.d).2

lemma projective_deRham : Projective B.R X.HN :=
  have := X.finite_deRham
  X.uniform_deRhamDimension.projective

public lemma period_injective {x} (hx : Function.Injective (B.evaluate x)) :
    Function.Injective (X.period x) :=
  have := X.projective_deRham
  injective_of_isBaseChange_of_flat hx (X.period_baseChange x)

lemma finrank_spanMap_add_dimension_quotient (S : Submodule B.R X.HN) (x) :
    finrank ℂ (S.spanMap (X.period x)) + dimension (X.HN ⧸ S) x =
      dimension X.HN B.rationalPoint :=
  have := X.finite_deRham
  have := (X.period_baseChange x).finite
  (add_comm ..).trans ((fundamental (X.period_baseChange x) S).trans (X.uniform_deRhamDimension ..))

lemma quotient_projective_of_constant_finrank (S : Submodule B.R X.HN)
    (h : ∀ x y, finrank ℂ (S.spanMap (X.period x)) = finrank ℂ (S.spanMap (X.period y))) :
    Projective B.R (X.HN ⧸ S) := by
  have := X.finite_deRham
  refine Uniform.projective fun x y => ?_
  exact Nat.add_left_cancel (by rw [X.finrank_spanMap_add_dimension_quotient S x,h x y,X.finrank_spanMap_add_dimension_quotient])

lemma period_spanMap_hodge (p x) :
    (X.Fdr p).spanMap (X.period x) = CohomologyFiber.F X.cell (B.toPoint x) X.d p :=
  (CohomologyBaseChange.F_test X.good _ _ (CohomologyBaseChange.cut X.good p X.d).1 x).1

lemma finrank_period_hodge_eq (p x y) :
    finrank ℂ ((X.Fdr p).spanMap (X.period x)) =
      finrank ℂ ((X.Fdr p).spanMap (X.period y)) := by
  obtain ⟨b,u⟩ := CohomologyBaseChange.cut X.good p X.d
  rw [period_spanMap_hodge, period_spanMap_hodge, (CohomologyBaseChange.F_test X.good _ _ b x).2, (CohomologyBaseChange.F_test X.good _ _ b y).2, u x y]

lemma hodgeQuotient_projective (p) : Projective B.R (X.HN ⧸ X.Fdr p) := X.quotient_projective_of_constant_finrank _ (X.finrank_period_hodge_eq p)

/-- Bundle part of BundleTheory. -/
public lemma deRhamBundle : DeRhamBundle X := by
  obtain ⟨x,hx⟩ := exists_injective_evaluation B
  let Y := CohomologyBaseChange.fiber X.cell x
  let g := (CohomologyFiber.bch X.cell (B.toPoint x) X.d ℂ)
  have e (p s) : s ∈ X.Fdr p ↔ g (X.period x s) ∈ Y.F (.id _) X.d p := by
    change _ ↔ X.period x s ∈ CohomologyFiber.F ..
    rw [← X.period_spanMap_hodge]
    have := X.hodgeQuotient_projective p
    exact ⟨Submodule.mem_spanMap_of_mem _,mem_of_mem_spanMap_of_flat_quotient hx (X.period_baseChange x) _⟩
  refine ⟨X.finite_deRham,X.projective_deRham,
    fun _ _ h s hs => (e _ _).mpr (Y.antitone_F _ _ h ((e _ _).mp hs)),
    ⟨0,top_unique (fun s _ => (e _ _).mpr (by rw [Y.F_eq_top _ _ le_rfl]; trivial))⟩, ?_,
    X.hodgeQuotient_projective,?_,X.period_baseChange,fun x p => X.period_spanMap_hodge p x⟩
  · obtain ⟨p,h⟩ := Y.F_eventually_bot (.id _) X.d
    refine ⟨p,bot_unique fun s hs => (X.period_injective hx) (g.injective ?_)⟩
    rw [map_zero,map_zero]
    have := (e _ _).mp hs
    rwa [h] at this
  · intro A _ σ Z f c
    refine ⟨X.bc_pull c,fun p => ?_⟩
    change (CohomologyBaseChange.inc p X.cell X.d).range.spanMap _ = (CohomologyBaseChange.inc p Z X.d).range
    rw [← Submodule.map_top, Submodule.spanMap_map (CohomologyBaseChange.inc_pullT p f X.d),
      ((CohomologyBaseChange.cut X.good p X.d).1 f c).spanMap_top, Submodule.map_top]

omit [EvalFacts] [Fintype ι] in
lemma pullB_period_high (w x s) :
    pullB (B.toPoint x) ℂ X.d (X.cut_proj w) ((X.high w).period x s) =
      X.period x (pullN X.d (X.cut_proj w) s) := by
  exact (periodN_pullN_vertical (X.cut_proj w) (B.evaluate x) s).symm

variable (flag : CohomologyFiberFiltrations)
include flag

lemma period_spanMap_weight (w x) :
    (X.algebraicWeight w).spanMap (X.period x) = CohomologyFiber.W X.cell (B.toPoint x) X.d w :=
  (span_range ((X.high w).period_baseChange x) _ _ _ (X.pullB_period_high w x)).trans (flag.cut _ _ _ _ X.good).symm

lemma period_spanMap_hodgeWeight (p w x) :
    (X.hodgeWeightIntersection p w).spanMap (X.period x) =
      (X.Fdr p).spanMap (X.period x) ⊓ (X.algebraicWeight w).spanMap (X.period x) := by
  rw [hodgeWeightIntersection, Submodule.spanMap_map (X.pullB_period_high w x), period_spanMap_hodge,
    (CohomologyFiber.strict _ _ _ _).2, period_spanMap_hodge,X.period_spanMap_weight flag, flag.cut _ _ _ _ X.good,
    inf_comm]

lemma finrank_period_weight_eq (w x y) :
    finrank ℂ ((X.algebraicWeight w).spanMap (X.period x)) =
      finrank ℂ ((X.algebraicWeight w).spanMap (X.period y)) := by
  rw [X.period_spanMap_weight flag, X.period_spanMap_weight flag]
  exact finrank_eq_of_linearEquiv (X.transport ℂ (.mk (PathConnectedSpace.somePath x y))) _ _
    (fun v => (X.transport_mem_weight_iff flag _ w v).symm)

lemma finrank_period_hodgeWeight_eq (p w x y) :
    finrank ℂ ((X.hodgeWeightIntersection p w).spanMap (X.period x)) =
      finrank ℂ ((X.hodgeWeightIntersection p w).spanMap (X.period y)) := by
  let f := X.Fdr p
  let s := X.algebraicWeight w
  let j := X.hodgeWeightIntersection p w
  have := X.finite_deRham
  have both (z) :
      finrank ℂ (j.spanMap (X.period z)) + finrank ℂ ((f ⊔ s).spanMap (X.period z)) =
        finrank ℂ (f.spanMap (X.period B.rationalPoint)) + finrank ℂ (s.spanMap (X.period B.rationalPoint)) := by
    have := (X.period_baseChange z).finite
    unfold f s j
    rw [Submodule.spanMap_sup,X.period_spanMap_hodgeWeight flag,add_comm,
      Submodule.finrank_sup_add_finrank_inf_eq, X.finrank_period_hodge_eq p z B.rationalPoint, X.finrank_period_weight_eq flag w z B.rationalPoint]
  have u : Uniform B (X.HN ⧸ j) :=
    (uniform_pair (N := X.HN ⧸ (f ⊔ s)) (fun z z' => by
      have := both z; have := both z'
      have := X.finrank_spanMap_add_dimension_quotient j z; have := X.finrank_spanMap_add_dimension_quotient j z'
      have := X.finrank_spanMap_add_dimension_quotient (f ⊔ s) z; have := X.finrank_spanMap_add_dimension_quotient (f ⊔ s) z'
      omega)).1
  exact Nat.add_right_cancel (by rw [X.finrank_spanMap_add_dimension_quotient _ x,u x y,X.finrank_spanMap_add_dimension_quotient])

end

/-! ## Coordinates -/

variable [Fintype n] (cal : FamilyCalibration) {x : B.domain} (b : X.Mark n x)
include cal

public lemma periodCoordinates_baseChange [Mixed] [EvalFacts] : IsBC (B.evaluate x) (X.periodCoordinates b) :=
  ((IsBC.iff_bijective_id (X.coords b)).mpr
    (Function.bijective_iff_has_inverse.mpr ⟨_,X.vec_coords cal b,X.coords_vec cal b⟩)).comp
  (X.period_baseChange x)

variable [Mixed] [EvalFacts]

public lemma periodCoordinates_spanMap_hodge (p) : (X.Fdr p).spanMap (X.periodCoordinates b) = X.F b p := by
  rw [X.spanMap_periodCoordinates cal, period_spanMap_hodge]; rfl

variable (flag : CohomologyFiberFiltrations)

public lemma periodCoordinates_spanMap_weight (flag : CohomologyFiberFiltrations) (w) :
    (X.algebraicWeight w).spanMap (X.periodCoordinates b) = X.W b w := by
  rw [X.spanMap_periodCoordinates cal, X.period_spanMap_weight flag]; rfl

include flag in
public lemma periodCoordinates_spanMap_hodgeWeight (p w) :
    (X.hodgeWeightIntersection p w).spanMap (X.periodCoordinates b) = X.F b p ⊓ X.W b w := by
  rw [← X.periodCoordinates_spanMap_hodge cal, ← X.periodCoordinates_spanMap_weight cal b flag, X.spanMap_periodCoordinates cal, X.spanMap_periodCoordinates cal, X.spanMap_periodCoordinates cal,
    X.period_spanMap_hodgeWeight flag, Submodule.comap_inf]

omit [Mixed] [EvalFacts] in
lemma finrank_spanMap_periodCoordinates (U) :
    finrank ℂ (Submodule.spanMap (X.periodCoordinates b) U) =
      finrank ℂ (U.spanMap (X.period x)) := by
  rw [X.spanMap_periodCoordinates cal]
  exact finrank_eq_of_linearEquiv (LinearEquiv.ofBijective _ (X.vec_bijective cal b)) _ _ (fun _ => .rfl)

public lemma finrank_hodge_eq {y} (b' : X.Mark n y) (p) :
    finrank ℂ (X.F b p) = finrank ℂ (X.F b' p) := by
  rw [← X.periodCoordinates_spanMap_hodge cal, ← X.periodCoordinates_spanMap_hodge cal b',
    X.finrank_spanMap_periodCoordinates cal, X.finrank_spanMap_periodCoordinates cal, X.finrank_period_hodge_eq p x y]

include flag in
public lemma finrank_hodgeWeight_eq {y} (b' : X.Mark n y) (p w) :
    finrank ℂ ↥(X.F b p ⊓ X.W b w) =
      finrank ℂ ↥(X.F b' p ⊓ X.W b' w) := by
  rw [← X.periodCoordinates_spanMap_hodgeWeight cal b flag, ← X.periodCoordinates_spanMap_hodgeWeight cal b' flag,
    X.finrank_spanMap_periodCoordinates cal, X.finrank_spanMap_periodCoordinates cal, X.finrank_period_hodgeWeight_eq flag p w x y]

/-! ## Projectors -/

variable [DecidableEq n] (e : X.Frame n)

lemma exists_projector_in_frame (U : Submodule B.R X.HN) [Projective B.R (X.HN ⧸ U)] :
    ∃ D : Matrix n n B.R, IsIdempotentElem D ∧ ∀ (x : B.domain) (b : X.Mark n x),
      (X.realization e b).dRSub (U.spanMap (X.periodCoordinates b)) = (D.map (B.evaluate x)).mulVecLin.range := by
  obtain ⟨p,r,h⟩ := exists_projector_of_projective_quotient U
  refine ⟨LinearMap.toMatrix e e p, ?_, fun x b => ?_⟩
  · unfold IsIdempotentElem
    rw [← LinearMap.toMatrix_comp, h]
  let c := (X.comparison e b).val.mulVecLin
  have bc : IsBC (B.evaluate x) (c.comp (X.periodCoordinates b)) :=
    ((IsBC.iff_bijective_id _).mpr ((X.comparison e b).toLin.toLinearEquiv.bijective)).comp (X.periodCoordinates_baseChange cal b)
  change (U.spanMap _).map c = _
  rw [← r, ← Submodule.spanMap_eq_map, Submodule.spanMap_spanMap]
  refine span_range bc _ _ _ fun s => ?_
  change _ *ᵥ ((X.comparison e b).val *ᵥ X.periodCoordinates b s) = (X.comparison e b).val *ᵥ X.periodCoordinates b (p s)
  rw [X.comparison_mulVec_periodCoordinates cal, X.comparison_mulVec_periodCoordinates cal, ← LinearMap.toMatrix_mulVec_repr e]
  exact funext fun i => ((B.evaluate x).map_mulVec _ _ i).symm

public lemma exists_hodgeProjector (p : ℤ) :
    ∃ D : Matrix n n B.R, IsIdempotentElem D ∧ ∀ (x : B.domain) (b : X.Mark n x),
      (X.realization e b).dRSub (X.F b p) = (D.map (B.evaluate x)).mulVecLin.range := by
  have := X.hodgeQuotient_projective p
  simpa only [X.periodCoordinates_spanMap_hodge cal] using X.exists_projector_in_frame cal e (X.Fdr p)

include flag in
public lemma exists_weightProjector (w : ℤ) :
    ∃ D : Matrix n n B.R, IsIdempotentElem D ∧ ∀ (x : B.domain) (b : X.Mark n x),
      (X.realization e b).dRSub (X.W b w) = (D.map (B.evaluate x)).mulVecLin.range := by
  have := X.quotient_projective_of_constant_finrank _ (X.finrank_period_weight_eq flag w)
  simpa only [X.periodCoordinates_spanMap_weight cal _ flag] using X.exists_projector_in_frame cal e (X.algebraicWeight w)

end CohomologyFamily
end OAI.NumberTheory.Transcendence.IteratedPeriods
