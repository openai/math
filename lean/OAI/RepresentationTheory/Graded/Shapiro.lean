import OAI.RepresentationTheory.Graded.CofreeComparison

/-!
A bounded version of the Shapiro comparison for induced equivariant complexes.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}

namespace DilationGroup.CompatibleAction

theorem image (h : S.CompatibleAction C α) (m : α.Intertwines ρ f) (l : ChainCompatible C D f)
    (s : Function.Surjective f) : S.CompatibleAction D ρ where
  compat z x y := by
    obtain ⟨w, rfl⟩ := s y
    rw [← m, ← l.grade.scale, h.compat, m, l.grade.scale]
  d x y := by
    obtain ⟨w, rfl⟩ := s y
    rw [← m, ← l.d, h.d, m, l.d]

theorem quot (h : S.CompatibleAction C α) {T : Submodule ℂ U}
    (k : Subcomplex C T) (m : α.Stable T) :
    S.CompatibleAction k.quot (α.quot T m) :=
  h.image (α.maps_quot _ _) k.out T.mkQ_surjective

end DilationGroup.CompatibleAction

/-- Chain-level lower bound on δ. -/
abbrev BoundedBelow (C : Complex ℂ U) (k : ℤ) :=
  SupportedIn C.toGrading (fun i => k ≤ totalDegree i)

theorem add_delta (i j : Degree) : totalDegree (i+j) = totalDegree i + totalDegree j := by
  simp [totalDegree]; abel

variable {k : ℤ}

theorem DilationGroup.cofreeComplex_boundedBelow (S : DilationGroup P) (h : BoundedBelow C k) :
    BoundedBelow (S.cofreeComplex C) k :=
  S.within.tensor h (by
    rintro i j ⟨n, rfl⟩ ge
    simpa [add_delta] using ge)

theorem DilationGroup.twistingCochain_boundedBelow (pos : S.Positive) (p : Prop)
    (ha : S.CompatibleAction C α) (h : BoundedBelow C k) :
    BoundedBelow ((S.twistingCochain_tau p).cx ha) k :=
  (CurrentAlgebra.positive_component pos p).tensor h (by
    rintro i j ⟨d, n, rfl, _⟩ ge
    simpa [add_delta, CurrentAlgebra.δ_bidegree] using ge.trans (le_add_of_nonneg_left (Int.natCast_nonneg d)))

theorem SemidirectProduct.ce_fullCE (B : SemidirectProduct S R O)
    (ha : S.CompatibleAction C α) (h : BoundedBelow C k) :
    BoundedBelow (B.ce ha) k :=
  (DilationGroup.twistingCochain_boundedBelow B.positive True (B.compatibleAction ha) h).preimage
    (B.into ha).grade (Submodule.subtype_injective _)

theorem BoundedBelow.coneExact {i : Degree} (h : BoundedBelow C k) (j : BoundedBelow D k)
    (hi : totalDegree i + 1 < k) : ConeExact C D f i := by
  intro x y hx hy _ _
  have : x = 0 := by
    by_contra e
    have := h hx e
    simp [add_delta, show totalDegree step = 1 from rfl] at this
    omega
  subst x
  have : y = 0 := by
    by_contra e
    have := j hy e
    omega
  subst y
  exact ⟨0, 0, by simp⟩

namespace ShortExactComplex

theorem ce
    (c : ShortExactComplex C D E f g) (B : SemidirectProduct S R O)
    (h : S.CompatibleAction C α) (j : S.CompatibleAction D ρ) (k : S.CompatibleAction E σ)
    (mf : α.Intertwines ρ f) (mg : ρ.Intertwines σ g) :
    ShortExactComplex (B.ce h) (B.ce j) (B.ce k) (B.coeff mf) (B.coeff mg) where
  left := B.chainCompatible_coeff h j mf c.left
  right := B.chainCompatible_coeff j k mg c.right
  toShortExact := by
    have r := c.toShortExact.lTensor (R.Form True)
    constructor
    · exact fun _ _ e => Subtype.ext (r.inj (congrArg Subtype.val e))
    · exact fun _ => Subtype.ext (r.zero _)
    · intro y hy
      obtain ⟨x, m, e⟩ := B.reductive.invariants_lift (B.diagonalAction_maps mf) y.property
        (r.lift (congrArg Subtype.val hy))
      exact ⟨⟨x, m⟩, Subtype.ext e⟩
    · intro z
      obtain ⟨y, m, e⟩ := B.reductive.invariants_lift (B.diagonalAction_maps mg) z.property
        (r.surj _)
      exact ⟨⟨y, m⟩, Subtype.ext e⟩

end ShortExactComplex

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable
    {U' V' W' : Type}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
    {C' : Complex ℂ U'} {D' : Complex ℂ V'} {E' : Complex ℂ W'}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

namespace SemidirectProduct.Map
variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    (m : B.Map B')

/-- A shadow hypothesis ensuring exactness of induction. -/
def HasEquivariantProjection : Prop :=
  ∃ s : P' → N, IsRegular S'.O R.O s ∧
    ∀ n y, s (m.p (B.inc n) * y) = n * s y

/-- The universal property at evaluation at one. Use with equivariance. -/
def Induced (ρ' : RationalRep S'.O V') (ρ : RationalRep S.O V) (l : V' →ₗ[ℂ] V) : Prop :=
  ∀ θ : P' → V, IsPolynomial S'.O θ →
    (∀ x y, θ (m.p x * y) = ρ x (θ y)) →
    ∃! v, ∀ y, l (ρ' y v) = θ y

/-- Action on polynomials in the induced model (for proving exactness). -/
def inductionAction (ρ : RationalRep S.O V) : RationalRep S.O (S'.O ⊗[ℂ] V) :=
  ((S'.regular.left).along m.p m.arrow.reg).tensor ρ

private theorem invariant_lift
    {ρ : RationalRep S.O V} {σ : RationalRep S.O W} {g : V →ₗ[ℂ] W}
    (mg : ρ.Intertwines σ g)
    (v : V) (hv : v ∈ (B.onN ρ).invariants) (hw : g v ∈ σ.invariants) :
    ∃ u ∈ ρ.invariants, g u = g v := by
  refine ⟨(B.onG ρ).project B.reductive.mean v, (B.mem_invariants ρ _).mpr
    ⟨B.reductive.project_mem _ _, ?_⟩, ?_⟩
  · intro n
    change ρ (B.inc n) (integrate _ (fun x => B.onG ρ x v)) = integrate _ (fun x => B.onG ρ x v)
    rw [← integrate_map _ ((B.onG ρ).poly v)]
    apply congrArg
    funext x
    have e := hv (B.reductiveAction.ad x⁻¹ n)
    have e' := congrArg (ρ (B.con x)) e
    simpa [B.inc_reductiveAction_ad, ← ρ.mul, ← mul_assoc] using e'
  · have gm : (B.onG ρ).Intertwines (B.onG σ) g := fun _ => mg _
    rw [gm.project]
    exact B.reductive.project_of_mem _ (fun _ => hw _)

variable {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}
    {α' : RationalRep S'.O U'} {ρ' : RationalRep S'.O V'} {σ' : RationalRep S'.O W'}

theorem inductionAction_read (x : P) (y : P') (t : S'.O ⊗[ℂ] V) :
    evalTensor y (m.inductionAction ρ x t) = ρ x (evalTensor ((m.p x)⁻¹ * y) t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul => simp [inductionAction]; rfl

theorem inductionAction_fixed (x : P) (t : S'.O ⊗[ℂ] V) :
    m.inductionAction ρ x t = t ↔
    ∀ y, evalTensor (m.p x * y) t = ρ x (evalTensor y t) := by
  constructor
  · intro h y
    conv_lhs => rw [← h, m.inductionAction_read, inv_mul_cancel_left]
  · exact fun h => evalTensor_ext fun y => by rw [inductionAction_read,← h,mul_inv_cancel_left]

private theorem read_lTensor (y : P') (g : V →ₗ[ℂ] W) (t : S'.O ⊗[ℂ] V) :
    evalTensor y (g.lTensor _ t) = g (evalTensor y t) := by
  induction t <;> simp [*]

theorem inductionAction_maps {g : V →ₗ[ℂ] W} (mg : ρ.Intertwines σ g) :
    (m.inductionAction ρ).Intertwines (m.inductionAction σ) (g.lTensor _) :=
  fun _ _ => evalTensor_ext fun _ => by simp [read_lTensor,inductionAction_read,mg _]

variable {m}

theorem HasEquivariantProjection.lift (sh : m.HasEquivariantProjection)
    {g : V →ₗ[ℂ] W} (mg : ρ.Intertwines σ g) (surj : Function.Surjective g)
    {θ : P' → W} (ht : IsPolynomial S'.O θ)
    (et : ∀ x y, θ (m.p x * y) = σ x (θ y)) :
    ∃ φ : P' → V, IsPolynomial S'.O φ ∧
      (∀ x y, φ (m.p x * y) = ρ x (φ y)) ∧
      ∀ y, g (φ y) = θ y := by
  obtain ⟨s, r, e⟩ := sh
  obtain ⟨l, hl⟩ := section_surj g surj
  have rx : IsRegular S'.O S.O (fun y => B.inc (s y)) := B.arrow.reg.comp r
  let h (y : P') := ρ (B.inc (s y)) (l (σ (B.inc (s y))⁻¹ (θ y)))
  have hp : IsPolynomial S'.O h :=
    ((ht.app (l := fun y => σ (B.inc (s y))⁻¹)
      (fun w => (σ.poly w).comp (S.regular.reg_inv.comp rx))).map l).app
      (l := fun y => ρ (B.inc (s y))) (fun v => (ρ.poly v).comp rx)
  have hn : tensorOfFun S'.O h ∈ (B.onN (m.inductionAction ρ)).invariants :=
    fun n => (m.inductionAction_fixed _ _).mpr fun y => by
      simp [hp.evalTensor_tensorOfFun, h, e, et, ← RationalRep.mul]
  have hg (y : P') : evalTensor y (g.lTensor _ (tensorOfFun S'.O h)) = θ y := by
    simp [read_lTensor, hp.evalTensor_tensorOfFun, h, mg _, hl, ← σ.mul]
  obtain ⟨t, hm, eq⟩ := invariant_lift (m.inductionAction_maps mg) _ hn
    (fun x => (m.inductionAction_fixed _ _).mpr fun y => by simp [hg, et])
  exact ⟨_, poly_readAt t, fun x => (m.inductionAction_fixed x _).mp (hm x),
    fun y => by rw [← read_lTensor,eq,hg]⟩

theorem induced_iff {a : V' →ₗ[ℂ] V} :
    m.Induced ρ' ρ a ↔
      (∀ θ : P' → V, IsPolynomial S'.O θ →
        (∀ x y, θ (m.p x * y) = ρ x (θ y)) →
        ∃ v, ∀ y, a (ρ' y v) = θ y) ∧
      ∀ v, (∀ y, a (ρ' y v) = 0) → v = 0 := by
  constructor
  · intro h
    exact ⟨fun θ p e => (h θ p e).exists,
      fun _ z => (h _ (IsPolynomial.const 0) (by simp)).unique z (by simp)⟩
  · rintro ⟨e, z⟩ θ p r
    obtain ⟨v, hv⟩ := e θ p r
    exact ⟨v, hv, fun w hw => sub_eq_zero.mp
        (z _ (fun y => by rw [map_sub, map_sub, hv, hw y, sub_self]))⟩

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {f' : U' →ₗ[ℂ] V'} {g' : V' →ₗ[ℂ] W'}
    {a : U' →ₗ[ℂ] U} {b : V' →ₗ[ℂ] V} {c : W' →ₗ[ℂ] W}

theorem Induced.unique (h : m.Induced α' α a)
    {u v : U'} (e : ∀ y, a (α' y u) = a (α' y v)) : u = v :=
  sub_eq_zero.mp ((induced_iff.mp h).2 _ (fun y => by rw [map_sub, map_sub, e, sub_self]))

theorem HasEquivariantProjection.right (sh : m.HasEquivariantProjection)
    (h' : ShortExact f' g') (h : ShortExact f g)
    (mf' : α'.Intertwines ρ' f') (mf : α.Intertwines ρ f)
    (mg' : ρ'.Intertwines σ' g') (mg : ρ.Intertwines σ g)
    (eb : m.Equivariant ρ' ρ b)
    (ab : ∀ u, b (f' u) = f (a u))
    (bc : ∀ v, c (g' v) = g (b v))
    (ia : m.Induced α' α a) (ib : m.Induced ρ' ρ b) :
    m.Induced σ' σ c := by
  rw [induced_iff]
  constructor
  · intro θ hp e
    obtain ⟨φ, pp, pe, pθ⟩ := sh.lift mg h.surj hp e
    obtain ⟨v, hv⟩ := (ib φ pp pe).exists
    exact ⟨g' v, fun y => by rw [← mg', bc, hv, pθ]⟩
  · intro w z
    obtain ⟨v, rfl⟩ := h'.surj w
    choose q hq using fun y => h.lift (y := b (ρ' y v)) (by rw [← bc, mg', z])
    have qp : IsPolynomial S'.O q :=
      IsPolynomial.comap f h.inj (((ρ'.poly v).map b).congr fun y => (hq y).symm)
    obtain ⟨u, hu⟩ := (ia q qp (fun x y => h.inj (by rw [hq, mf, hq, RationalRep.mul, eb]))).exists
    have e : f' u = v :=
      ib.unique fun y => by rw [← mf',ab,hu,hq]
    rw [← e, h'.zero]

end SemidirectProduct.Map

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable
    {U' V' W' : Type}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
    {C' : Complex ℂ U'} {D' : Complex ℂ V'} {E' : Complex ℂ W'}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}
variable {f' : U' →ₗ[ℂ] V'} {g' : V' →ₗ[ℂ] W'}
    {α' : RationalRep S'.O U'} {ρ' : RationalRep S'.O V'} {σ' : RationalRep S'.O W'}
    {a : U' →ₗ[ℂ] U} {b : V' →ₗ[ℂ] V} {c : W' →ₗ[ℂ] W}
    {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'} {m : B.Map B'}

namespace DilationGroup
variable (S : DilationGroup P) (α : RationalRep S.O U)

def cofreeLift (f : U →ₗ[ℂ] V) : U →ₗ[ℂ] S.cofree V :=
  f.lTensor _ ∘ₗ α.coact

theorem cofreeLift_read (f : U →ₗ[ℂ] V) (x : P) (u : U) :
    evalTensor x (S.cofreeLift α f u) = f (α x u) := by
  change evalTensor x (f.lTensor _ (α.coact u)) = _
  rw [← α.evalTensor_coact]
  induction α.coact u <;> simp [*]

theorem cofreeLift_maps (f : U →ₗ[ℂ] V) :
    α.Intertwines (S.cofreeAct V) (S.cofreeLift α f) :=
  fun _ _ => evalTensor_ext fun _ => by simp [cofreeLift_read,RationalRep.mul]

variable {S α}

theorem CompatibleAction.cofreeLift_chainCompatible (h : S.CompatibleAction C α)
    (l : ChainCompatible C D f) :
    ChainCompatible C (S.cofreeComplex D) (S.cofreeLift α f) :=
  ⟨graded_iff.mpr fun z u => evalTensor_ext fun _ => by
      rw [cofreeComplex_scale, cofreeLift_read, cofreeLift_read, ← l.grade.scale, h.compat],
    fun u => evalTensor_ext fun _ => by rw [cofreeComplex_d_read,cofreeLift_read,cofreeLift_read,← l.d,h.d]⟩

theorem cofreeLift_id_injective : Function.Injective (S.cofreeLift α LinearMap.id) := by
  intro u v e
  simpa [cofreeLift_read] using congrArg (evalTensor (1 : P)) e

end DilationGroup

namespace SemidirectProduct.Map
open DilationGroup

theorem Induced.cofreeLift_injective (ind : m.Induced α' α a) :
    Function.Injective (S'.cofreeLift α' a) := by
  intro u v e
  exact ind.unique fun y => by simpa [cofreeLift_read] using congrArg (evalTensor y) e

variable (m)

theorem cofreePull_equivar :
    m.Equivariant (S'.cofreeAct U) (S.cofreeAct U) (m.arrow.cofreePull U) :=
  m.arrow.cofreePull_act

theorem cofreeLift_square (ea : m.Equivariant α' α a) (u : U') :
    m.arrow.cofreePull U (S'.cofreeLift α' a u) = S.cofreeLift α LinearMap.id (a u) :=
  evalTensor_ext fun _ => by simp [cofreeLift_read,ea _]

theorem cofreePull_induced :
    m.Induced (S'.cofreeAct U) (S.cofreeAct U) (m.arrow.cofreePull U) := by
  rw [induced_iff]
  constructor
  · intro θ p e
    exact ⟨tensorOfFun S'.O _, fun y => evalTensor_ext fun x => by
      rw [DilationMap.read_cofreePull, cofree_read,
        (p.map (evalTensor 1)).evalTensor_tensorOfFun, e, cofree_read, one_mul]⟩
  · intro t ht
    exact evalTensor_ext fun y => by simpa using congrArg (evalTensor (1 : P)) (ht y)

@[reducible] local instance cofree_add : AddCommGroup (S.cofree U) := inferInstance
@[reducible] local instance cofree_module : Module ℂ (S.cofree U) := inferInstance

theorem cofreePull_commutativeCoefficients (u : U) :
    m.invariantMap m.cofreePull_equivar (B'.commutativeCoefficientsCofree U u) =
      B.commutativeCoefficientsCofree U u := by
  have e : m.arrow.cofreePull U (S'.constantCoefficients U u) = S.constantCoefficients U u :=
    evalTensor_ext fun _ => by simp
  apply Subtype.ext
  change m.raw (m.arrow.cofreePull U) (1 ⊗ₜ[ℂ] S'.constantCoefficients U u) =
    1 ⊗ₜ[ℂ] S.constantCoefficients U u
  simp [e]

attribute [local instance] cofree_add cofree_module

theorem cofreePull_shapiro (C : Complex ℂ U) :
    QuasiIso (B'.ce (S'.cofree_compatible C)) (B.ce (S.cofree_compatible C))
      (m.invariantMap (m.cofreePull_equivar (U := U))) :=
  (B'.commutativeCoefficients_quasiIso C).pre
    (m.chainCompatible _ _ m.cofreePull_equivar (m.arrow.cofreePull_chainCompatible C))
    ((B.commutativeCoefficients_quasiIso C).congr fun u => (m.cofreePull_commutativeCoefficients
          u).symm)

variable {m}

theorem coeff_square
    (mf' : α'.Intertwines ρ' f') (mf : α.Intertwines ρ f)
    (ea : m.Equivariant α' α a) (eb : m.Equivariant ρ' ρ b)
    (e : ∀ x, b (f' x) = f (a x))
    (t : B'.sections α') :
    m.invariantMap eb (B'.coeff mf' t) = B.coeff mf (m.invariantMap ea t) := by
  apply Subtype.ext
  simp only [invariantMap_val, coeff_val]
  induction t.val <;> simp [*]

variable {i : Degree} {k : ℤ}

/-- Statement in one degree. -/
private def ShapiroBound (m : B.Map B') (k : ℤ) (i : Degree) : Prop :=
  ∀ {X' X : Type} [AddCommGroup X'] [AddCommGroup X]
    [Module ℂ X'] [Module ℂ X]
    {F' : Complex ℂ X'} {F : Complex ℂ X} {η' : RationalRep S'.O X'} {η : RationalRep S.O X}
    {t : X' →ₗ[ℂ] X}
    (j' : S'.CompatibleAction F' η') (j : S.CompatibleAction F η),
    BoundedBelow F' k → BoundedBelow F k →
    ∀ (e : m.Equivariant η' η t),
      ChainCompatible F' F t → m.Induced η' η t →
      ConeExact (B'.ce j') (B.ce j) (m.invariantMap e) i

private theorem shift_via (sh : m.HasEquivariantProjection) (ih : ShapiroBound m k (i-step))
    (ha' : S'.CompatibleAction C' α') (ha : S.CompatibleAction C α)
    (hb' : S'.CompatibleAction D' ρ') (hb : S.CompatibleAction D ρ)
    (h' : ShortExactComplex C' D' E' f' g') (h : ShortExactComplex C D E f g)
    (mf' : α'.Intertwines ρ' f') (mf : α.Intertwines ρ f)
    (mg' : ρ'.Intertwines σ' g') (mg : ρ.Intertwines σ g)
    (k' : BoundedBelow D' k) (kb : BoundedBelow D k)
    (ea : m.Equivariant α' α a) (eb : m.Equivariant ρ' ρ b)
    (lb : ChainCompatible D' D b)
    (ia : m.Induced α' α a) (ib : m.Induced ρ' ρ b)
    (ab : ∀ x, b (f' x) = f (a x))
    (fb : ConeExact (B'.ce hb') (B.ce hb) (m.invariantMap eb) i) :
    ConeExact (B'.ce ha') (B.ce ha) (m.invariantMap ea) i := by
  obtain ⟨c, e⟩ := factor_ker (f := g') (g := g ∘ₗ b) (by
    intro v z
    obtain ⟨u, rfl⟩ := h'.lift z
    change g (b (f' u)) = 0
    rw [ab, h.zero])
  have bc : ∀ v, c (g' v) = g (b v) := e
  have ec : m.Equivariant σ' σ c := by
    intro x w
    obtain ⟨v, rfl⟩ := h'.surj w
    rw [← mg', bc, eb, mg, bc]
  have lc : ChainCompatible E' E c :=
    h'.right.cancel_right h'.surj (by
      rw [show c ∘ₗ g' = g ∘ₗ b from LinearMap.ext e]
      exact h.right.comp lb)
  have ic := sh.right h'.toShortExact h.toShortExact mf' mf mg' mg eb ab bc ia ib
  have hc' := hb'.image mg' h'.right h'.surj
  have hc := hb.image mg h.right h.surj
  exact fb.drop (h'.ce _ ha' hb' hc' mf' mg')
    (h.ce _ ha hb hc mf mg) (m.chainCompatible hb' hb eb lb)
    (coeff_square mf' mf ea eb ab)
    (coeff_square mg' mg eb ec bc)
    (ih hc' hc (k'.image h'.right.grade h'.surj)
      (kb.image h.right.grade h.surj) ec lc ic)

private theorem shapiroBound_shift (sh : m.HasEquivariantProjection)
    (ih : ShapiroBound m k (i-step)) :
    ShapiroBound m k i := by
  intro X' X _ _ _ _ F' F η' η t j' j k' k e l ind
  have mf' := S'.cofreeLift_maps η' t
  have mf := S.cofreeLift_maps η LinearMap.id
  exact shift_via sh ih j' j (S'.cofree_compatible F) (S.cofree_compatible F)
    (ShortExactComplex.quot (j'.cofreeLift_chainCompatible l) ind.cofreeLift_injective)
    (ShortExactComplex.quot (j.cofreeLift_chainCompatible (ChainCompatible.id F)) cofreeLift_id_injective)
    mf' mf
    ((S'.cofreeAct X).maps_quot _ mf'.range)
    ((S.cofreeAct X).maps_quot _ mf.range)
    (S'.cofreeComplex_boundedBelow k) (S.cofreeComplex_boundedBelow k)
    e m.cofreePull_equivar (m.arrow.cofreePull_chainCompatible F)
    ind m.cofreePull_induced (m.cofreeLift_square e) ((m.cofreePull_shapiro F).coneExact i)

private theorem shapiroBound (sh : m.HasEquivariantProjection) : ShapiroBound m k i := by
  suffices ∀ n : ℕ, ∀ d : Degree, totalDegree d + 1 < k + n → ShapiroBound m k d from
    @this ((totalDegree i + 2 - k).toNat) i (by omega)
  intro n
  induction n with
  | zero =>
    intro d hd X' X _ _ _ _ F' F η' η t j' j k' k e _ _
    exact (B'.ce_fullCE j' k').coneExact (B.ce_fullCE j k) (by simpa using hd)
  | succ n ih =>
    intro d hd
    exact shapiroBound_shift sh (ih _ (by
      have := add_delta (d-step) step
      rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this
      omega))

theorem shapiro (sh : m.HasEquivariantProjection)
    (h' : S'.CompatibleAction C' α') (h : S.CompatibleAction C α)
    (k₀ : BoundedBelow C k) (ea : m.Equivariant α' α a) (l : ChainCompatible C' C a)
    (ind : m.Induced α' α a) :
    QuasiIso (B'.ce h') (B.ce h) (m.invariantMap ea) :=
  QuasiIso.of_coneExact (m.chainCompatible h' h ea l)
    (fun _ => shapiroBound sh h' h
      ((S'.cofreeComplex_boundedBelow k₀).preimage (h'.cofreeLift_chainCompatible l).grade
          ind.cofreeLift_injective)
      k₀ ea l ind)

end SemidirectProduct.Map

end

end OAI.RepresentationTheory.Graded
