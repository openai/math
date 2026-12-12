module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.Baer
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.Flat.TorsionFree


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Groups Matrix Function Arith.Local TensorProduct

variable {K : IntermediateField ℚ ℂ} {P : Pred K}
variable {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
variable {A : Sys K a} {B : Sys K b}
variable {R : Type} [CommRing R] [Algebra R ℂ]

def boundaryR (R : Type) [CommRing R] [Algebra R ℂ] (A : Sys K a) (B : Sys K b) :
    Matrix b a R →ₗ[R] Cochains K b a :=
  ((boundary A B).restrictScalars R).comp ((Algebra.linearMap R ℂ).mapMatrix)

/-- Intermediate criterion permitting the construction. -/
structure Presentation (R : Type) [CommRing R] [Algebra R ℂ] (P : Pred K)
    (A : Sys K a) (B : Sys K b) : Prop where
  boundary (f : Matrix b a R) :
    ∃ x : Extension P A B, x.cochain = boundaryR R A B f
  equiv (x y : Extension P A B) (f : Matrix b a R) :
    x.X.IsHom y.X (fromBlocks 1 (f.map (algebraMap R ℂ)) 0 1) ↔
      x.cochain - y.cochain = boundaryR R A B f
  baer (x y : Extension P A B) (r : R) : ∃ z, IsBaer x y z (algebraMap R ℂ r)

lemma Good.rational (g : Good P) (ha : P A) (hb : P B) : Presentation ℚ P A B where
  boundary _ := g.boundary_extension ha hb (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩)
  equiv x y _ := x.equiv_iff g y (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩)
  baer x y _ := g.baer ha hb x y (isRationalPoint_iff.mpr ⟨_, rfl⟩)

lemma Good.integral (g : Good P) (ha : WithZ P A) (hb : WithZ P B) :
    Presentation ℤ (WithZ P) A B where
  boundary f := g.integral_boundary_extension ha hb (Over.intMap f)
  equiv x y f := x.forget.equiv_iff g y.forget (Over.intMap f).rational
  baer := g.integral_baer ha hb

namespace Presentation

variable (h : Presentation R P A B)

include h

lemma zero : 0 ∈ Set.range (Extension.cochain (P := P) (A := A) (B := B)) := by
  simpa using h.boundary 0

lemma linear (x y : Extension P A B) (r : R) :
    ∃ z : Extension P A B, z.cochain = x.cochain + r • y.cochain := by
  obtain ⟨z, hz⟩ := h.baer x y r
  exact ⟨z, hz.cochain.trans (by rw [algebraMap_smul])⟩

/-- Module of realizable cochains. -/
def C : Submodule R (Cochains K b a) where
  carrier := Set.range (Extension.cochain (P := P) (A := A) (B := B))
  zero_mem' := h.zero
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (one_smul R y.cochain) ▸ h.linear x y 1
  smul_mem' := by
    rintro r _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := h.zero
    obtain ⟨z, hz⟩ := h.linear x y r
    exact ⟨z, by rwa [hx, zero_add] at hz⟩

def point (x : Extension P A B) : h.C := ⟨x.cochain, x, rfl⟩

lemma point_surjective : Surjective h.point :=
  fun ⟨_, _, rfl⟩ => ⟨_, rfl⟩

def d : Matrix b a R →ₗ[R] h.C := (boundaryR R A B).codRestrict h.C h.boundary

/-- The Baer group/module. -/
abbrev ExtM : Type := h.C ⧸ h.d.range

def proj : h.C →ₗ[R] h.ExtM := h.d.range.mkQ

lemma proj_surjective : Surjective h.proj := Submodule.mkQ_surjective _

lemma exact : Function.Exact h.d h.proj :=
  fun _ => Submodule.Quotient.mk_eq_zero _

def cls (x : Extension P A B) : h.ExtM := h.proj (h.point x)

lemma isExt : IsExt R h.cls where
  surjective := h.proj_surjective.comp h.point_surjective
  eq_iff x y := by
    rw [cls, cls, ← sub_eq_zero, ← map_sub, h.exact]
    exact exists_congr fun f => (eq_comm.trans Subtype.ext_iff).trans (h.equiv x y f).symm
  baerExists := h.baer
  baer x y z r he := by
    have : h.point z = h.point x + r • h.point y :=
      Subtype.ext (he.cochain.trans (by rw [algebraMap_smul]; rfl))
    rw [cls, this, map_add, map_smul, cls, cls]

end Presentation

/-! ## Rational compatibility -/

lemma matrix_base (m n : Type) [Finite m] [Finite n] (S : Type) [CommRing S] :
    IsBaseChange S ((Algebra.linearMap ℤ S).mapMatrix :
      Matrix m n ℤ →ₗ[ℤ] Matrix m n S) :=
  ((IsBaseChange.linearMap ℤ S).finitePow n).finitePow m

namespace RationalCompatibility

variable (q : Presentation ℚ P A B) (z : Presentation ℤ (WithZ P) A B)

/-- Inclusion of cochain modules. -/
def inc : z.C →ₗ[ℤ] q.C :=
  z.C.subtype.codRestrict (q.C.restrictScalars ℤ)
    (fun ⟨_, x, h⟩ => ⟨x.forget, h⟩)

lemma square (f : Matrix b a ℤ) :
    inc q z (z.d f) = q.d ((Algebra.linearMap ℤ ℚ).mapMatrix f) := by
  apply Subtype.ext
  change boundary A B (f.map (algebraMap ℤ ℂ)) =
    boundary A B ((f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ))
  rfl

def map : z.ExtM →ₗ[ℤ] q.ExtM := z.d.range.liftQ
  ((q.proj.restrictScalars ℤ).comp (inc q z)) (by
    rintro _ ⟨f, rfl⟩
    change q.proj (inc q z (z.d f)) = 0
    rw [q.exact, square]; exact ⟨_, rfl⟩)

lemma isBase (h : IsBaseChange ℚ (inc q z)) :
    IsBaseChange ℚ (map q z) :=
  IsBaseChange.of_right_exact ℚ _ _ _ (LinearMap.ext (square q z)) rfl
    (matrix_base ..) h z.exact z.proj_surjective q.exact q.proj_surjective

lemma inc_isBase (g : Good P) (ha : WithZ P A) (hb : WithZ P B) :
    IsBaseChange ℚ (inc q z) := by
  suffices IsLocalizedModule (nonZeroDivisors ℤ) (inc q z) from
    IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ) ℚ _
  constructor
  · intro d
    rw [Module.End.isUnit_iff]
    change Bijective (fun c : q.C => d.val • c)
    simp_rw [← Int.cast_smul_eq_zsmul ℚ]
    have hd : (d.val : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
    exact ⟨smul_right_injective _ hd, fun c => ⟨_, smul_inv_smul₀ hd _⟩⟩
  · rintro ⟨_, x, rfl⟩
    obtain ⟨d, hd, hzero⟩ := g.clear_rho x.mem
    let cq := d • q.point x
    obtain ⟨y, hy⟩ := q.point_surjective cq
    have he : y.cochain = d • x.cochain := congrArg Subtype.val hy
    have hz : y.X.ZFrame := by
      rw [y.zFrame_iff (g.etale y.mem) (g.etale ha.1) (g.etale hb.1) ha.2 hb.2, he]
      intro p σ
      have ho := hzero p σ
      rw [Int.cast_smul_eq_zsmul] at ho
      exact ho.submatrix Sum.inl Sum.inr
    let yz : Extension (WithZ P) A B := ⟨y.X, ⟨y.mem, hz⟩, y.left, y.right⟩
    exact ⟨(z.point yz, ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩), hy.symm⟩
  · intro x y he
    have : x = y := Subtype.ext (congrArg (Subtype.val (p := (· ∈ q.C))) he)
    exact ⟨1, by rw [this]⟩

lemma compat (g : Good P) (ha : WithZ P A) (hb : WithZ P B) :
    ∃ e : ℚ ⊗[ℤ] z.ExtM ≃ₗ[ℚ] q.ExtM, ∀ x, e (1 ⊗ₜ z.cls x) = q.cls x.forget := by
  refine ⟨(isBase q z (inc_isBase q z g ha hb)).equiv, fun x => ?_⟩
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

end RationalCompatibility

/-! ## Reduction of the adic assertion to injectivity at the level of cochains -/

namespace Presentation

variable (z : Presentation ℤ P A B) (p : Nat.Primes)

/-- Evaluation at p, extended by ℤp-linearity. -/
def eval : ℤ_[p] ⊗[ℤ] z.C →ₗ[ℤ] (GK K → Matrix b a ℂ) :=
  TensorProduct.lift {
    toFun := fun c => stdEmbInt p.val c • ((LinearMap.proj p).comp z.C.subtype)
    map_add' := by intros; simp [add_smul]
    map_smul' := by intros; rw [map_zsmul, smul_assoc]; rfl
  }

lemma eval_tmul (c : ℤ_[p]) (x : z.C) :
    z.eval p (c ⊗ₜ x) = stdEmbInt p.val c • x.val p := by
  erw [eval, TensorProduct.lift.tmul]
  rfl

lemma eval_d (t : ℤ_[p] ⊗[ℤ] Matrix b a ℤ) :
    z.eval p (z.d.lTensor _ t) =
      (H.boundary A B (((matrix_base b a ℤ_[p]).equiv t).map (stdEmbInt p.val))) p := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hu hv => simp [hu, hv, Matrix.map_add _ (map_add _)]
  | tmul c f =>
    rw [LinearMap.lTensor_tmul, eval_tmul, IsBaseChange.equiv_tmul]
    have e :
        (c • (Algebra.linearMap ℤ ℤ_[p]).mapMatrix f).map (stdEmbInt p.val) =
          stdEmbInt p.val c • f.map (algebraMap ℤ ℂ) := by
      ext
      simp [LinearMap.mapMatrix]
    rw [e, map_smul]
    rfl

lemma proj_tensor_kernel (hi : Injective (z.eval p)) (u : ℤ_[p] ⊗[ℤ] z.C) :
    z.proj.lTensor _ u = 0 ↔ ∃ f : Matrix b a ℤ_[p],
      z.eval p u = H.boundary A B (f.map (stdEmbInt p.val)) p := by
  rw [lTensor_exact _ z.exact z.proj_surjective]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, z.eval_d p t⟩
  · rintro ⟨f, hf⟩
    obtain ⟨t, rfl⟩ := (matrix_base ..).equiv.surjective f
    exact ⟨t, hi ((z.eval_d p t).trans hf.symm)⟩

lemma criterion (hi : Injective (z.eval p)) (ha : A.Etale) (hb : B.Etale)
    {ι : Type} [Fintype ι] (x : ι → Extension P A B) (hx : ∀ i, (x i).X.Etale)
    (c : ι → ℤ_[p]) :
    (∑ i, c i ⊗ₜ[ℤ] z.cls (x i)) = 0 ↔
      ∃ f : Matrix b a ℚ_[p], (∀ k j, ‖f k j‖ ≤ 1) ∧
        ∀ σ, (∑ i, (c i : ℚ_[p]) • (x i).cocycle p σ) = etAct A B p σ f - f := by
  rw [coboundary_iff ha hb p x hx c]
  have e := z.proj_tensor_kernel p hi (∑ i, c i ⊗ₜ z.point (x i))
  simp only [map_sum, LinearMap.lTensor_tmul, eval_tmul] at e
  refine e.trans (exists_congr fun f => ?_)
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rfl

end Presentation

/-- Injectivity after local extension follows from injectivity tested
by finitely many integral coordinates. -/
private lemma lattice_test {ι : Type} [Finite ι] {M : Type} [AddCommGroup M]
    (p : Nat.Primes) (eval : ℤ_[p] ⊗[ℤ] M →ₗ[ℤ] (ι → ℂ))
    (he : ∀ c x, eval (c ⊗ₜ x) = stdEmbInt p.val c • eval (1 ⊗ₜ x))
    (hi : ∀ x, eval (1 ⊗ₜ x) = 0 → x = 0)
    (hz : ∀ x i, eval (1 ⊗ₜ x) i ∈ (⊥ : Subring ℂ)) :
    Module.Finite ℤ M ∧ Injective eval := by
  choose f hf using (fun x i => Subring.mem_bot.mp (hz x i))
  let f' : M →+ (ι → ℤ) :=
    { toFun := f
      map_zero' := by
        funext i
        apply_fun (fun y : ℤ => (y : ℂ))
        · simp [hf]
        · exact Int.cast_injective
      map_add' := by
        intro x y
        funext i
        apply_fun (fun y : ℤ => (y : ℂ))
        · simp [hf, tmul_add]
        · exact Int.cast_injective }
  let g := f'.toIntLinearMap
  have gi : Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change f x = 0 at hx
    apply hi
    ext
    simp [← hf, hx]
  refine ⟨.of_injective _ gi, ?_⟩
  let base := (IsBaseChange.linearMap ℤ ℤ_[p]).finitePow ι
  have comm (t : ℤ_[p] ⊗[ℤ] M) (i) :
      eval t i = stdEmbInt p.val (base.equiv (g.lTensor _ t) i) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | tmul c x =>
      rw [he, LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul]
      change _ = stdEmbInt p.val (c * algebraMap ℤ ℤ_[p] (f x i))
      simp [hf]
  intro t u h
  refine Module.Flat.lTensor_preserves_injective_linearMap g gi
    (base.equiv.injective (funext fun i => stdEmbInt_injective p.val ?_))
  rw [← comm, ← comm, h]

namespace Presentation

/-- Assume all extensions are covered by a single envelope. -/
lemma finite_eval {Q : Pred K} (E : Envelope Q)
    (z : Presentation ℤ (WithZ P) A B)
    (het : ∀ x : Extension (WithZ P) A B, x.X.Etale)
    (hQ : ∀ x : Extension (WithZ P) A B, Q x.X) (p : Nat.Primes) :
    Module.Finite ℤ z.C ∧ Injective (z.eval p) := by
  let encode : (GK K → Matrix b a ℂ) →ₗ[ℂ] (E.idx × b × a → ℂ) :=
    { toFun := fun f i => ∑ σ ∈ E.samples p i.1, E.extract p i.1 σ * f σ i.2.1 i.2.2
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  have coeff (x : Extension (WithZ P) A B) (s i j) :
      encode (x.cochain p) (s, i, j) = E.op x.X s (.inl i) (.inr j) := by
    rw [E.eq_localOp (hQ x) p, Envelope.localOp, Matrix.sum_apply]
    rfl
  let f := (encode.restrictScalars ℤ).comp (z.eval p)
  have one (x) (s i j) :
      f (1 ⊗ₜ z.point x) (s, i, j) = E.op x.X s (.inl i) (.inr j) := by
    simp only [f, LinearMap.comp_apply, eval_tmul, map_one, one_smul]
    exact coeff x s i j
  obtain ⟨hfin, hi⟩ := lattice_test p f
    (by simp [f, eval_tmul]) (by
      intro y hy
      obtain ⟨x, rfl⟩ := z.point_surjective y
      refine Subtype.ext ?_
      ext ℓ σ i j
      change (x.X.rho ℓ σ).val (.inl i) (.inr j) = 0
      rw [E.expansion (hQ x)]
      simp [Matrix.sum_apply, ← one, hy])
    (by
      rintro y ⟨s, i, j⟩
      obtain ⟨x, rfl⟩ := z.point_surjective y
      rw [one]
      exact E.op_int (hQ x) (het x) x.mem.2 s _ _)
  exact ⟨hfin, fun _ _ h => hi (congrArg encode h)⟩

end Presentation

lemma map_rho_trace (ha : A.Etale) (p : Nat.Primes) (σ) :
    stdEmb p.val (A.rhoAdic p σ).val.trace = (A.rho p σ).val.trace := by
  rw [← ha.map_val_rhoAdic]
  simp [Matrix.trace]

lemma Extension.rho_trace (ha : A.Etale) (hb : B.Etale)
    (x : Extension P A B) (hx : x.X.Etale) (p σ) :
    (x.X.rhoAdic p σ).val.trace = (B.rhoAdic p σ).val.trace + (A.rhoAdic p σ).val.trace := by
  apply (stdEmb p.val).injective
  rw [map_rho_trace hx, map_add, map_rho_trace hb, map_rho_trace ha, x.rho]
  simp [Matrix.trace, Fintype.sum_sum_type]

variable {ℓ : Nat.Primes} {S : Ramification K}

lemma Good.data {Q : Pred K} (g : Good (T P ℓ S))
    (ha : TI P ℓ S A) (hb : TI P ℓ S B)
    (E : Envelope Q) (hQ : ∀ x : Extension (TI P ℓ S) A B, Q x.X) :
    Nonempty (IntegralData P ℓ S A B) := by
  have ea := g.etale ha.1
  have eb := g.etale hb.1
  have et (x : Extension (TI P ℓ S) A B) : x.X.Etale := g.etale x.mem.1
  have q := g.rational ha.1 hb.1
  have z := g.integral ha hb
  have h := z.finite_eval E et hQ
  have := (h ℓ).1
  exact ⟨{
    E := z.ExtM
    cls := z.cls
    isExt := z.isExt
    V := q.ExtM
    clsQ := q.cls
    isExtQ := q.isExt
    finite := Module.Finite.of_surjective z.proj z.proj_surjective
    rational := RationalCompatibility.compat q z g ha hb
    realization p x :=
      ⟨x.continuous_cocycle ea (et x) p, x.integral_cocycle ha.2 ea (et x) p,
        x.crossed ea eb (et x) p, by rintro rfl; exact x.inertia_cocycle⟩
    criterion p _ _ x c := z.criterion p (h p).2 ea eb x (fun _ => et _) c
  }⟩

theorem GoodIntegralExtensions.assemblyStep (coef : CoefficientBound) (env : Envelopes) :
    GoodIntegralExtensions := by
  intro K _ P g ℓ S a b _ _ _ _ A B ha hb
  let Θ : Traces K ℓ := fun _ _ σ => {(B.rhoAdic ℓ σ).val.trace + (A.rhoAdic ℓ σ).val.trace}
  obtain ⟨U, hU, h⟩ := coef K P g ℓ S Θ (Fintype.card (b ⊕ a))
  have g' := g.forT ℓ S
  obtain ⟨E⟩ := env K _ g' ℓ U hU
  refine g'.data ha hb E (fun x => h le_rfl ⟨x.mem.1, fun _ _ _ σ _ => ?_⟩)
  exact Finset.mem_singleton.mpr
    (x.rho_trace (g'.etale ha.1) (g'.etale hb.1) (g'.etale x.mem.1) ℓ σ)

end OAI.NumberTheory.Transcendence.MumfordTate.H
