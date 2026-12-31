module
public import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
public import OAI.NumberTheory.Langlands.Period.Factor.Statement
public import OAI.NumberTheory.Langlands.Period.Factor.Detect
public import OAI.NumberTheory.Langlands.LocalWD.P.Comparison

/-!
# Factors and period operators
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open ArithmeticGeometry.Langlands

open scoped TensorProduct
open Function Module Filter Topology

open LocalWD

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)

variable [PeriodRings] [PeriodRingFacts]
variable (X Y : FRep (QpBar p) (AbsGal K)) (H : OpenSubgroup (AbsGal K))

omit [PeriodRings] [PeriodRingFacts] in
lemma openEmbedding : IsOpenEmbedding (pGal K p h) :=
  (pClosure K p h).isOpenEmbedding_galMap (finite_pClosure K p h)

omit [PeriodRings] [PeriodRingFacts] in
lemma open_range : IsOpen (Set.range (gal h H)) :=
  ((openEmbedding h).comp (H.isOpen.isOpenEmbedding_subtypeVal)).isOpen_range

omit [PeriodRings] [PeriodRingFacts] in
lemma surv : Surjective (factor h H) := by
  intro τ
  have b : Bijective (τ.liftNormal (QpBar p)) := Algebra.IsAlgebraic.algHom_bijective _
  exact ⟨AlgEquiv.ofBijective _ b,AlgHom.ext (fun x => τ.liftNormal_commutes _ x)⟩

lemma F_mem (x) : F X x ∈ D h X H ↔ x ∈ D h X H :=
  (X.comp H.toSubgroup.subtype).stPhi_mem_iff _ _

omit [PeriodRings] [PeriodRingFacts] in
lemma step {P : ℤ → Prop} (zero : P 0) (eq : ∀ i, P (1+i) ↔ P i)
    (i) : P i :=
  Int.inductionOn' i 0 zero (fun k _ ih => by rwa [add_comm,eq]) (fun k _ ih => by
    rw [← eq, show 1+(k-1) = k by omega]; exact ih)

lemma Fn_mem (x) (n : ℤ) : (F X ^ n) x ∈ D h X H ↔ x ∈ D h X H := by
  induction n using step with
  | zero => simp
  | eq i => rw [zpow_add,zpow_one,LinearEquiv.mul_apply,F_mem]

omit [PeriodRingFacts] in
lemma mem_D {x} : x ∈ D h X H ↔ ∀ g ∈ H, descent h X g x = x :=
  ⟨fun r g hg => r ⟨g,hg⟩,fun r g => r g g.property⟩

omit [PeriodRingFacts] in
lemma descent_mem {g} (hg : g ∈ Subgroup.normalizer (H : Set (AbsGal K)))
    {x} (hx : x ∈ D h X H) : descent h X g x ∈ D h X H := by
  rw [mem_D] at *
  intro a ha
  rw [← Module.End.mul_apply, ← map_mul, show a*g = g*(g⁻¹*a*g) by group, map_mul,
    Module.End.mul_apply,hx _ ((Subgroup.mem_normalizer_iff'' (H := H.toSubgroup)).mp hg a |>.mp ha)]

lemma W_mem {w} (hw : Normalizes H w) {x} (hx : x ∈ D h X H) :
    W h X w x ∈ D h X H :=
  descent_mem h X H hw ((Fn_mem ..).mpr hx)

abbrev galois (g : AbsGal K) := P.gal p (pGal K p h g)
abbrev weil := P.ws (pClosure K p h)

section Coordinates

variable {ι : Type} [Fintype ι] (b : Basis ι (QpBar p) X)

omit [PeriodRingFacts] [LocalFld K] [IsUltrametricDist K] in
lemma coords_F (x i) :
    PT.coords b (F X x) i = P.phi p (PT.coords b x i) := by
  rw [show F X x = PT.map LinearMap.id _ x from rfl, PT.coords_map_right]
  rfl

omit [PeriodRingFacts] [LocalFld K] [IsUltrametricDist K] in
lemma coords_Fn (x i) (n : ℤ) :
    PT.coords b ((F X ^ n) x) i = (P.phi p ^ n) (PT.coords b x i) := by
  induction n using step with
  | zero => simp
  | eq n =>
    rw [zpow_add,zpow_add,zpow_one,zpow_one,LinearEquiv.mul_apply,
      AlgEquiv.mul_apply,coords_F,(P.phi p).injective.eq_iff]

omit [LocalFld K] [IsUltrametricDist K] in
lemma coords_N (x i) :
    PT.coords b (N X x) i = P.d p (PT.coords b x i) :=
  PT.coords_map_right ..

variable [DecidableEq ι]

omit [PeriodRingFacts] in
lemma coords_descent (g x) :
    PT.coords b (descent h X g x) =
      (mat (P.A p) b b (X.ρ g)).mulVec (galois h g ∘ PT.coords b x) :=
  X.coords_diag _ _ _ _

omit [PeriodRingFacts] in
lemma coords_W (w x) :
    PT.coords b (W h X w x) =
      (mat (P.A p) b b (X.ρ (LocalWeil.toGalois K w))).mulVec
        (weil h w ∘ PT.coords b x) := by
  rw [W,coords_descent]
  refine congrArg (Matrix.mulVec _) (funext fun i => ?_)
  rw [comp_apply,coords_Fn]
  rfl

end Coordinates

def constant (c : base h H) : P.A p :=
  (1 : QpBar p) ⊗ₜ[ℚ_[p]] (BSt.base (gal h H) c)

def Smooth (a : P.A p) : Prop :=
  ∀ᶠ g in 𝓝 (1 : AbsGal K), galois h g a = a

lemma smooth_constant (c) : Smooth h (constant h H c) := by
  filter_upwards [H.isOpen.mem_nhds H.one_mem] with g hg
  have eq : (pClosure K p h).galMap g • (BSt.base (gal h H) c) = BSt.base (gal h H) c :=
    (BSt.regular (open_range h H)).fixed c ⟨g,hg⟩
  simp [galois,constant,P.gal,eq]

lemma constant_smul (c x) :
    constant h H c • x = PT.rmul _ _ _ (BSt.base (gal h H) c) (x : Space X) := by
  apply (PT.coords (finBasis _ X)).injective
  funext i
  rw [map_smul,PT.coords_rmul,Pi.smul_apply]
  rfl

abbrev Rigid := P.Rigid (pClosure K p h)

lemma N_constant (r : Rigid h) (c x) :
    N X (constant h H c • x) = constant h H c • N X x := by
  apply (PT.coords (finBasis _ X)).injective
  funext i
  rw [coords_N,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,coords_N,
    smul_eq_mul,Derivation.leibniz,(r _ (smooth_constant h H c)).1,smul_zero,add_zero]

lemma W_constant (r : Rigid h) (w c x) :
    W h X w (constant h H c • x) = constant h H c • W h X w x := by
  apply (PT.coords (finBasis _ X)).injective
  rw [map_smul,coords_W,coords_W,map_smul,← Matrix.mulVec_smul]
  refine congrArg (Matrix.mulVec _) (funext fun i => ?_)
  have eq : weil h w (constant h H c) = _ := (r _ (smooth_constant h H c)).2.1 w
  rw [comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,eq]
  rfl

omit [PeriodRings] [PeriodRingFacts] in
lemma finite_base : FiniteDimensional ℚ_[p] (base h H) :=
  fixedUnram.finite (open_range h H)

lemma finite : FiniteDimensional (QpBar p) (D h X H) :=
  FRep.finiteDSt (X.comp H.toSubgroup.subtype) (open_range h H)

lemma factors (r : Rigid h) : Factors h X H := by
  have r' := BSt.regular (open_range h H)
  have := finite_base h H
  have := finite h X H
  exact {
    finite := inferInstance
    base_finite := inferInstance
    F := F_mem h X H
    sum := by
      rw [finsum_eq_sum_of_fintype]
      apply PT.finrank_eq_sum
      exact fun c _ => r'.rmul_mem_periods (X.comp H.toSubgroup.subtype) (r'.fixed c)
    expected := fun adm => (adm.comparison r').dimension.2
    N := by
      intro τ x hx
      refine ⟨?_,fun c => ?_⟩
      · exact (FRep.DStN _ _ ⟨_,hx.1⟩).property
      rw [← constant_smul, ← N_constant h X H r, constant_smul, hx.2 c,map_smul]
    W := by
      intro w hw τ x hx
      refine ⟨W_mem _ _ _ hw hx.1,fun c => ?_⟩
      rw [← constant_smul, ← W_constant h X H r, constant_smul, hx.2 c,
        W,W,map_smul,map_smul]
  }
