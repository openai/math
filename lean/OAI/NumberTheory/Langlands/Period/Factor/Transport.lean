module
public import OAI.NumberTheory.Langlands.Period.Factor.Operators
public import OAI.NumberTheory.Langlands.LocalWD.Comparison

/-!
# Coordinates of period vectors with respect to a comparison frame
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open ArithmeticGeometry.Langlands

open scoped TensorProduct
open Function Module Filter Topology

open LocalWD

section Helpers

variable {m n R S k : Type} [Fintype n]
  [CommRing R] [CommRing S] [Field k] [Algebra k R] [Algebra k S]

lemma eval_vec (f : R →ₐ[k] S) (M : Matrix m n R) (v : n → R) :
    f ∘ M.mulVec v = (M.map f).mulVec (f ∘ v) := by
  funext i; simp [Matrix.mulVec,dotProduct]

lemma equiv_vec (f : R ≃ₐ[k] S) (M : Matrix m n R) (v : n → R) :
    f ∘ M.mulVec v = (M.map f).mulVec (f ∘ v) := eval_vec f.toAlgHom M v

lemma deriv_vec (d : Derivation k R R) (M : Matrix m n R) (v : n → R)
    (hv : ∀ j, d (v j) = 0) :
    d ∘ M.mulVec v = (M.map d).mulVec v := by
  funext i; simp [Matrix.mulVec,dotProduct,d.leibniz,hv,mul_comm]

lemma mv_inj [Fintype m] [DecidableEq m] [DecidableEq n] {M : Matrix m n R} (h : MatInv M) :
    Injective M.mulVec := by
  exact LeftInverse.injective (g:=h.inv.mulVec)
    (fun x => by rw [Matrix.mulVec_mulVec,h.inv_mul,Matrix.one_mulVec])

end Helpers

open LocalWD

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)

variable [PeriodRings] [PeriodRingFacts]
variable (X Y : FRep (QpBar p) (AbsGal K)) (H : OpenSubgroup (AbsGal K))

section Columns

variable [LocalWDData]
variable {h X Y} {r : Rigid h}

variable (s : (P.comparison _ r).Frame X X.localWD)

/-- Coordinates in the comparison frame. -/
def column : Space X →ₗ[P.A p] (s.n → P.A p) :=
  s.inv.inv.mulVecLin.comp (PT.coords s.b).toLinearMap

lemma read (x) :
    s.Y.mulVec (column s x) = PT.coords s.b x := by
  unfold column
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, s.inv.mul_inv,
    Matrix.one_mulVec]
  rfl

def VectorSmooth (x : Space X) : Prop :=
  ∀ i, Smooth h (column s x i)

lemma smooth_column {x} (hx : x ∈ D h X H) : VectorSmooth s x := by
  intro i
  have hs : ∀ᶠ g in 𝓝 (1 : AbsGal K),
      mat (P.A p) s.b s.b (X.ρ g) * s.Y.map (galois h g) = s.Y := s.smooth
  filter_upwards [hs,H.isOpen.mem_nhds H.one_mem] with g eq hg
  have a := coords_descent h X s.b g x
  rw [(mem_D h X H).mp hx g hg, ← read s, equiv_vec,
    Matrix.mulVec_mulVec,eq] at a
  exact congrFun (mv_inj s.inv a.symm) i

lemma column_W (w) {x} (hx : VectorSmooth s x) :
    column s (W h X w x) =
      (mat (P.A p) s.c s.c (X.localWD.r.ρ w)).mulVec (column s x) := by
  have eq :
    mat (P.A p) s.b s.b (X.ρ (LocalWeil.toGalois K w)) *
      s.Y.map (weil h w) =
      s.Y * mat (P.A p) s.c s.c (X.localWD.r.ρ w) := s.weil w
  have c : (weil h w) ∘ (column s x) = column s x :=
    funext (fun i => (r _ (hx i)).2.1 w)
  apply mv_inj s.inv
  rw [read, coords_W, ← read s, equiv_vec, c, Matrix.mulVec_mulVec,
    eq,Matrix.mulVec_mulVec]

lemma column_N {x} (hx : VectorSmooth s x) :
    column s (N X x) = (mat (P.A p) s.c s.c X.localWD.N).mulVec (column s x) := by
  apply mv_inj s.inv
  have eq : s.Y.map (P.d p) = s.Y * mat (P.A p) s.c s.c X.localWD.N := s.mono
  rw [read,show PT.coords s.b (N X x) = P.d p ∘ PT.coords s.b x from
      funext (coords_N X s.b x), ← read s, deriv_vec _ _ _ (fun i => (r _ (hx i)).1),
    eq,Matrix.mulVec_mulVec]

variable (t : (P.comparison _ r).Frame Y Y.localWD)

lemma column_map (f : X.Hom Y) (x : Space X) :
    column t (PT.map f.toLinearMap LinearMap.id x) =
      (s.T t.toWeilFrame f).mulVec (column s x) := by
  apply mv_inj t.inv
  rw [read,Matrix.mulVec_mulVec,s.mul_T t.toWeilFrame f,
    ← Matrix.mulVec_mulVec,read,PT.coords_map_left s.b]
  rfl

end Columns

/-! ## Specialization on smooth entries -/

omit [PeriodRingFacts] in
lemma smooth_iff (a) : Smooth h a ↔ ∀ᶠ g in 𝓝 (1 : Gp p), P.gal p g a = a := by
  rw [← map_one (pGal K p h), ← (openEmbedding h).map_nhds_eq]
  rfl

omit [PeriodRingFacts] in
lemma gal_mul (g g' : Gp p) (a) :
    P.gal p (g*g') a = P.gal p g (P.gal p g' a) := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,h,k,map_add,map_add]
  | tmul a b => simp [P.gal,mul_smul]

omit [PeriodRingFacts] in
lemma smooth_gal (γ : Gp p) {a} (ha : Smooth h a) : Smooth h (P.gal p γ a) := by
  rw [smooth_iff] at *
  have tend : Tendsto (fun g => γ⁻¹*g*γ) (𝓝 1) (𝓝 1) := by
    have c : Continuous (fun g => γ⁻¹*g*γ) := by fun_prop
    simpa using c.tendsto 1
  filter_upwards [tend.eventually ha] with g hg
  rw [← gal_mul,show g*γ = γ * (γ⁻¹*g*γ) by group,gal_mul,hg]

def eval (γ : Gp p) : P.A p →ₐ[QpBar p] BdR p :=
  (P.eps p).comp (P.gal p γ).toAlgHom

omit [PeriodRingFacts] in
lemma eval_one (a : P.A p) : eval 1 a = P.eps p a := by
  rw [eval,AlgHom.comp_apply]
  congr 1
  apply (P.gal p 1).injective
  exact (gal_mul 1 1 a).symm.trans (by rw [one_mul])

omit [PeriodRingFacts] in
lemma eval_pure (γ : Gp p) (a) :
    eval γ ((1:QpBar p) ⊗ₜ[ℚ_[p]] a) = algebraMap (BSt p) (BdR p) (γ • a) := by
  simp [eval,P.eps,P.gal]

lemma eval_ne_zero (γ : Gp p) (a) (ha : a ≠ 0) :
    eval γ ((1:QpBar p) ⊗ₜ[ℚ_[p]] a) ≠ 0 := by
  rw [eval_pure,map_ne_zero_iff _ (BSt.injective p)]
  intro e
  apply ha
  rw [← inv_smul_smul γ a,e,smul_zero]

lemma eval_constant (γ : Gp p) (c : base h H) :
    eval γ (constant h H c) = algebraMap _ _ (factor h H γ c) := by
  rw [constant,eval_pure, ← BdR.smul_st,BSt.map_base,BdR.smul_bar]
  rfl

lemma eval_smooth (r : Rigid h) (γ : Gp p) {a} (ha : Smooth h a) :
    ∃ y, algebraMap (QpBar p) _ y = eval γ a :=
  (r _ (smooth_gal h γ ha)).2.2

omit [PeriodRingFacts] in
lemma retract_exists (p : ℕ) [Fact p.Prime] :
    ∃ m : BdR p →ₗ[QpBar p] QpBar p, ∀ x, m (algebraMap _ _ x) = x := by
  obtain ⟨m,e⟩ := (Algebra.linearMap (QpBar p) (BdR p)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (QpBar p) (BdR p)).injective)
  exact ⟨m, DFunLike.congr_fun e⟩

def val (γ : Gp p) : P.A p →ₗ[QpBar p] QpBar p :=
  (retract_exists p).choose.comp (eval γ).toLinearMap

lemma val_smooth (r : Rigid h) (γ : Gp p) {a} (ha : Smooth h a) :
    algebraMap _ _ (val γ a) = eval γ a := by
  obtain ⟨y,hy⟩ := eval_smooth h r γ ha
  change algebraMap _ _ ((retract_exists p).choose (eval γ a)) = _
  rw [← hy,(retract_exists p).choose_spec]

omit [PeriodRingFacts] in
lemma val_mul (γ : Gp p) (a b : P.A p) (c)
    (h : eval γ a = algebraMap (QpBar p) _ c) :
    val γ (a*b) = c * val γ b := by
  change (retract_exists p).choose (eval γ (a*b)) = _
  rw [map_mul,h,← Algebra.smul_def,map_smul]
  rfl

/-! ## Transport to WD -/

variable [LocalWDData]
variable {h X Y} {r : Rigid h}

variable (s : (P.comparison _ r).Frame X X.localWD)

variable (γ : Gp p)

def transport : Space X →ₗ[QpBar p] X.localWD.r :=
  s.c.equivFun.symm.toLinearMap.comp
    ((LinearMap.pi (fun i => (val γ).comp (LinearMap.proj i))).comp
      ((column s).restrictScalars (QpBar p)))

lemma formula (x i) :
    s.c.equivFun (transport s γ x) i = val γ (column s x i) := by
  rw [transport,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

lemma transport_scalar (c x) :
    transport s γ (PT.rmul _ _ _ (BSt.base (gal h H) c) x) =
      factor h H γ c • transport s γ x := by
  apply s.c.equivFun.injective
  funext i
  rw [formula, ← constant_smul,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,formula]
  exact val_mul γ _ _ _ (eval_constant h H γ c)

variable (t : (P.comparison _ r).Frame Y Y.localWD)

lemma transport_linear (x) (y)
    (u : X.localWD.r →ₗ[QpBar p] Y.localWD.r)
    (M : Matrix t.n s.n (P.A p))
    (eq : column t y = M.mulVec (column s x))
    (m : M.map (eval γ) = mat (BdR p) s.c t.c u) :
    transport t γ y = u (transport s γ x) := by
  apply t.c.equivFun.injective
  funext i
  have hu : (LinearMap.toMatrix s.c t.c u).mulVec (s.c.equivFun (transport s γ x)) =
      t.c.equivFun (u (transport s γ x)) :=
    LinearMap.toMatrix_mulVec_repr ..
  rw [← hu,formula,eq]
  unfold Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [formula]
  exact val_mul γ _ _ _ (congrArg (fun z => z i j) m)

lemma transport_W (w) {x} (hx : x ∈ D h X H) :
    transport s γ (W h X w x) = X.localWD.r.ρ w (transport s γ x) :=
  transport_linear s γ s _ _ _ _ (column_W s w (smooth_column H s hx)) (map_mat ..)

lemma transport_N {x} (hx : x ∈ D h X H) :
    transport s γ (N X x) = X.localWD.N (transport s γ x) :=
  transport_linear s γ s _ _ _ _ (column_N s (smooth_column H s hx)) (map_mat ..)

lemma transport_map (f : X.Hom Y) (x) :
    transport t 1 (PT.map f.toLinearMap LinearMap.id x) =
      (s.map t f).r (transport s 1 x) := by
  apply transport_linear s 1 t _ _ (s.map t f).r.toLinearMap _ (column_map s t f x)
  refine Eq.trans ?_ (s.mat_wmap t.toWeilFrame f).symm
  ext i j
  exact eval_one _

lemma transport_injective :
    Injective ((transport s γ).domRestrict (fiber h X H (factor h H γ))) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x,hx⟩ e
  change transport s γ x = 0 at e
  have vel : eval γ ∘ column s x = 0 := by
    funext i
    rw [comp_apply, ← val_smooth h r γ (smooth_column H s hx.1 i),
      ← formula, e, map_zero, Pi.zero_apply,map_zero,Pi.zero_apply]
  have dot : eval γ ∘ PT.coords s.b x = 0 := by
    rw [← read s,eval_vec,vel,Matrix.mulVec_zero]
  have := finite_base h H
  exact Subtype.ext <| detect (BSt.regular (open_range h H)) _ (eval γ)
    (eval_ne_zero γ) (eval_constant h H γ)
    (X.comp H.toSubgroup.subtype) s.b x hx.1 hx.2 (congrFun dot)

include s in
lemma fiber_le (τ) : finrank (QpBar p) (fiber h X H τ) ≤ X.dim := by
  obtain ⟨g,rfl⟩ := surv h H τ
  have := LinearMap.finrank_le_finrank_of_injective (transport_injective H s g)
  rw [← s.dim]
  exact this

lemma transport_surjective (dim : Expected h X H) :
    Surjective ((transport s γ).domRestrict (fiber h X H (factor h H γ))) := by
  let τ := factor h H γ
  have fin := FiniteDimensional.of_injective _ (transport_injective H s γ)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (transport_injective H s γ)
  change finrank (QpBar p) (fiber h X H τ) = X.localWD.r.dim
  rw [s.dim]
  have := finite_base h H
  apply le_antisymm (fiber_le H s τ)
  by_contra! lt
  have a : (∑ v, finrank (QpBar p) (fiber h X H v)) <
      ∑ _v : base h H →ₐ[ℚ_[p]] QpBar p, X.dim :=
    Finset.sum_lt_sum (fun i _ => fiber_le H s i) ⟨τ,Finset.mem_univ _,lt⟩
  rw [Expected,(factors h X H r).sum,finsum_eq_sum_of_fintype] at dim
  simp [dim,AlgHom.card] at a

lemma realizes :
    Realizes h X H γ (transport s γ) :=
  ⟨fun c x _ => transport_scalar H s γ c x,
    fun _ => transport_N H s γ, fun w _ => transport_W H s γ w,
    transport_injective H s γ,transport_surjective H s γ⟩
