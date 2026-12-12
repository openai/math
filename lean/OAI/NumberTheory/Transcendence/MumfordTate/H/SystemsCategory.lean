module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCalc
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Groups Matrix Function Arith.Local

variable {K : IntermediateField ℚ ℂ} {P : Pred K}

lemma tensorClosed_T (h : RSys.Pred.TensorClosed P)
    (ℓ : Nat.Primes) (S : Ramification K) : RSys.Pred.TensorClosed (T P ℓ S) where
  unit := ⟨h.unit, fun _ _ => rfl⟩
  sum := fun _ _ _ _ _ _ _ _ hx hy => ⟨h.sum hx.1 hy.1, fun σ hσ => by
    rw [RSys.sum_rho, hx.2 σ hσ, hy.2 σ hσ]
    exact map_one glSum⟩
  tens := fun _ _ _ _ _ _ _ _ hx hy => ⟨h.tens hx.1 hy.1, fun σ hσ => by
    rw [RSys.tens_rho, hx.2 σ hσ, hy.2 σ hσ]
    exact map_one glTens⟩
  dual := fun _ _ _ _ hx => ⟨h.dual hx.1, fun σ hσ => by simp [hx.2 σ hσ]⟩
  subquotient := fun _ _ _ _ _ _ _ _ hy hs =>
    ⟨h.subquotient hy.1 hs, fun σ hσ => hs.T_one (hy.2 σ hσ)⟩

lemma Good.of_le {Q : Pred K} (g : Good P) (h : RSys.Pred.TensorClosed Q)
    (hle : Q ≤ P) : Good Q where
  toTensorClosed := h
  compare hx := g.compare (hle _ _ _ _ hx)
  lattice hx := g.lattice (hle _ _ _ _ hx)
  orbit hx := g.orbit (hle _ _ _ _ hx)

lemma Good.forT (g : Good P) (ℓ : Nat.Primes) (S : Ramification K) : Good (T P ℓ S) :=
  g.of_le (tensorClosed_T g.toTensorClosed ℓ S) fun _ _ _ _ hx => hx.1

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}

lemma Good.etale (g : Good P) (hx : P X) : X.Etale := (g.compare hx).etale

variable {ℓ : Nat.Primes} {U : Submodule ℂ (GK K → ℂ)}

namespace Restricted

lemma sand_mem (hx : Restricted P ℓ U X) {a b : Type*}
    (L : Matrix a n ℂ) (R : Matrix n b ℂ) (i j) :
    (fun σ => (L * (X.rho ℓ σ).val * R) i j) ∈ U := by
  have :
      (fun σ => (L * (X.rho ℓ σ).val * R) i j) =
        ∑ l, R l j • ∑ k, L i k • (fun σ => (X.rho ℓ σ).val k l) := by
    ext
    simp [Matrix.mul_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun _ _ =>
    U.smul_mem _ (Submodule.sum_mem _ fun _ _ => U.smul_mem _ (hx.2 _ _))

variable (h : RSys.Pred.TensorClosed P)
include h

lemma subquotient (hx : Restricted P ℓ U X) (hs : Y.Subquotient X) :
    Restricted P ℓ U Y := by
  obtain ⟨L, R, hLR⟩ := hs.exists_sandwich_T
  refine ⟨h.subquotient hx.1 hs, fun i j => ?_⟩
  simp only [RSys.rho, hLR]
  exact hx.sand_mem ..

lemma iso (hx : Restricted P ℓ U X) (hs : X.Isomorphic Y) :
    Restricted P ℓ U Y := hx.subquotient h hs.symm.subquotient

lemma empty (X : Sys K n) [IsEmpty n] : Restricted P ℓ U X :=
  ⟨h.empty X, fun i => isEmptyElim i⟩

lemma sum (hx : Restricted P ℓ U X) (hy : Restricted P ℓ U Y) :
    Restricted P ℓ U (X.sum Y) := by
  refine ⟨h.sum hx.1 hy.1, ?_⟩
  rintro (i|i) (j|j)
  · exact hx.2 i j
  · exact U.zero_mem
  · exact U.zero_mem
  · exact hy.2 i j

lemma iSum {ι : Type} [DecidableEq ι] [Fintype ι] {k : ι → Type}
    [∀ i, DecidableEq (k i)] [∀ i, Fintype (k i)] {Y : ∀ i, Sys K (k i)}
    (hy : ∀ i, Restricted P ℓ U (Y i)) : Restricted P ℓ U (RSys.iSum Y) :=
  RSys.Pred.iSum_of_sum (fun _ _ _ _ A => empty h A)
    (fun _ _ _ _ _ _ _ _ => sum h)
    (fun _ _ _ _ _ _ _ e hx => hx.iso h (RSys.isomorphic_reindex _ e)) hy

end Restricted

/-! ## Lattices -/

/-- Image of ℤₚ in ℂ. -/
def Zp (p : Nat.Primes) : Subring ℂ := (stdEmbInt p.val).range

lemma mem_Zp (p : Nat.Primes) (x : ℚ_[p]) :
    stdEmb p.val x ∈ Zp p ↔ ‖x‖ ≤ 1 :=
  ⟨by
    rintro ⟨y, hy⟩
    rw [← (stdEmb p.val).injective (show stdEmb p.val y = _ from hy)]
    exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

lemma int_of_local {x : ℂ} (hr : IsRationalPoint ℚ x) (h : ∀ p, x ∈ Zp p) :
    x ∈ (⊥ : Subring ℂ) := by
  obtain ⟨q, rfl⟩ := isRationalPoint_iff.mp hr
  have : q.den = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    let P : Nat.Primes := ⟨p, hp⟩
    let : Fact (Nat.Prime P.val) := ⟨hp⟩
    have one : ‖(q.den : ℤ_[P])‖ = 1 := by
      rw [← PadicInt.isUnit_iff]
      apply PadicInt.isUnit_den
      rw [← mem_Zp]
      simpa using h P
    exact (PadicInt.norm_natCast_lt_one_iff (p := P.val)).mpr hd |>.ne one
  rw [← Rat.coe_int_num_of_den_eq_one this, map_intCast]
  exact intCast_mem _ _

/-- Matrix entries in a subring. -/
def Over (R : Subring ℂ) {a b : Type*} (A : Matrix a b ℂ) : Prop :=
  A ∈ (R : Set ℂ).matrix

namespace Over

variable {R : Subring ℂ} {a b c d : Type*} {A B : Matrix a b ℂ}

lemma mono (h : Over R A) {S} (hle : R ≤ S) : Over S A := fun i j => hle (h i j)

lemma zero : Over R (0 : Matrix a b ℂ) := fun _ _ => R.zero_mem

lemma one [DecidableEq a] : Over R (1 : Matrix a a ℂ) := by
  intro i j
  rw [one_apply]
  split <;> simp

lemma add (h : Over R A) (g : Over R B) : Over R (A + B) :=
  fun i j => add_mem (h i j) (g i j)

lemma sub (h : Over R A) (g : Over R B) : Over R (A - B) :=
  fun i j => sub_mem (h i j) (g i j)

lemma neg (h : Over R A) : Over R (-A) := fun i j => neg_mem (h i j)

lemma mul [Fintype b] {C : Matrix b c ℂ} (h : Over R A) (g : Over R C) :
    Over R (A * C) := fun i j => sum_mem fun _ _ => mul_mem (h i _) (g _ j)

lemma csmul {r : ℂ} (hr : r ∈ R) (h : Over R A) : Over R (r • A) :=
  fun i j => mul_mem hr (h i j)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Matrix a b ℂ} (h : ∀ t ∈ s, Over R (f t)) :
    Over R (∑ t ∈ s, f t) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_mem fun t ht => h t ht i j

lemma transpose (h : Over R A) : Over R Aᵀ := fun i j => h j i

lemma submatrix (h : Over R A) (f : c → a) (g : d → b) : Over R (A.submatrix f g) :=
  fun i j => h (f i) (g j)

lemma blocks {C : Matrix a d ℂ} {D : Matrix c b ℂ} {E : Matrix c d ℂ}
    (h : Over R A) (hc : Over R C) (hd : Over R D) (he : Over R E) :
    Over R (fromBlocks A C D E) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact hc i j
  · exact hd i j
  · exact he i j

lemma intMap (M : Matrix a b ℤ) : Over R (M.map (algebraMap ℤ ℂ)) :=
  fun _ _ => by simp

lemma int_matrix (h : Over ⊥ A) : ∃ M : Matrix a b ℤ, M.map (algebraMap ℤ ℂ) = A := by
  choose m hm using (fun i j => Subring.mem_bot.mp (h i j))
  exact ⟨of m, Matrix.ext (fun i j => by simpa using hm i j)⟩

lemma rational {e f : Type} {M : Matrix e f ℂ} (h : Over ⊥ M) : IsRationalPoint ℚ M :=
  isRationalPoint_matrix_iff.mpr fun i j =>
    isRationalPoint_iff.mpr (h.mono (S := (algebraMap ℚ ℂ).range) bot_le i j)

end Over

lemma over_int {a b : Type} {A : Matrix a b ℂ} (hr : IsRationalPoint ℚ A)
    (h : ∀ p, Over (Zp p) A) : Over ⊥ A :=
  fun i j => int_of_local (isRationalPoint_matrix_iff.mp hr i j) (fun p => h p i j)

lemma clear_int {a b : Type} [Finite a] [Finite b] {A : Matrix a b ℂ}
    (hr : IsRationalPoint ℚ A) : ∃ d : ℤ, d ≠ 0 ∧ Over ⊥ ((d : ℂ) • A) := by
  obtain ⟨B, rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : a × b => B ij.1 ij.2)
  refine ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.prop, fun i j => ?_⟩
  obtain ⟨x, hx⟩ := hd (i, j)
  exact Subring.mem_bot.mpr ⟨x, by simpa using congrArg (algebraMap ℚ ℂ) hx⟩

lemma zFrame_iff (h : X.Etale) :
    X.ZFrame ↔ ∀ p σ, Over (Zp p) (X.rho p σ).val := by
  simp only [RSys.ZFrame, Over, Set.mem_matrix, ← h.map_val_rhoAdic, Matrix.map_apply,
    SetLike.mem_coe, mem_Zp]

lemma zFrame_iff_realize (h : X.Etale) :
    X.ZFrame ↔ ∃ ρ : GK K →* GL n ZHat, Continuous ρ ∧ ∀ p σ, X.rho p σ = realize ρ p σ := by
  constructor
  · intro hz
    refine exists_realize_of_local (fun x => X.rho x.1 x.2) h.map_mul fun p => ?_
    refine ⟨fun σ => of (fun i j => ⟨_, hz p σ i j⟩), ?_, h.map_val_rhoAdic p⟩
    exact continuous_matrix fun i j =>
      ((Units.continuous_val.comp (h.continuous_rhoAdic p)).matrix_elem i j).subtype_mk _
  · rintro ⟨ρ, -, hr⟩
    refine (zFrame_iff h).mpr fun p σ => ?_
    rw [hr]
    exact fun i j => ⟨(ρ σ).val i j p, rfl⟩

lemma rho_inv (h : X.Etale) (p σ) : X.rho p σ⁻¹ = (X.rho p σ)⁻¹ :=
  map_inv (h.rhoHom p) σ

lemma zFrame_dual (h : X.Etale) (hz : X.ZFrame) : X.dual.ZFrame := by
  refine (zFrame_iff h.dual).mpr fun p σ => ?_
  rw [RSys.dual_rho, glDual_val, ← rho_inv h]
  exact ((zFrame_iff h).mp hz p _).transpose

lemma Good.reframe (g : Good P) (hx : P X) {f : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hb : Bijective f.mulVec) :
    ∃ Y : Sys K m, P Y ∧ X.IsHom Y f := by
  have hk : X.IsSub f.mulVecLin.ker := by
    rw [LinearMap.ker_eq_bot.mpr hb.1]
    exact X.isSub_bot
  obtain ⟨Y, hf⟩ := hk.exists_codomain hr hb.2
  exact ⟨Y, g.toTensorClosed.epi hx hf hb.2, hf⟩

lemma Good.exists_Z (g : Good P) (hx : P X) :
    ∃ Y : Sys K n, X.Isomorphic Y ∧ WithZ P Y := by
  obtain ⟨ρ, b, hc, hr⟩ := g.lattice hx
  let B := GeneralLinearGroup.map (algebraMap ℚ ℂ) b⁻¹
  let Y := X.changeFrames B 1
  have hxy : X.Isomorphic Y := by
    refine ⟨_, RSys.isHom_changeFrames ?_ ?_, mbij_gl B⟩
    · exact isRationalPoint_gl_iff.mpr (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩)
    · exact isRationalPoint_gl_iff.mpr isRationalPoint_one
  have hy := g.toTensorClosed.iso hx hxy
  refine ⟨Y, hxy, hy, (zFrame_iff_realize (g.etale hy)).mpr ⟨ρ, hc, fun p σ => ?_⟩⟩
  have e : X.rho p σ = _ := hr p σ
  simp [Y, B, e, mul_assoc]

lemma Good.clear_rho (g : Good P) (hx : P X) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p σ, Over (Zp p) ((d : ℂ) • (X.rho p σ).val) := by
  obtain ⟨Y, ⟨f, hf, hb⟩, hy, hz⟩ := g.exists_Z hx
  obtain ⟨k, hk, he, -⟩ := hf.exists_inverse hb
  obtain ⟨d, hd, hk'⟩ := clear_int hk.rat
  obtain ⟨e, he0, hf'⟩ := clear_int hf.rat
  refine ⟨d * e, mul_ne_zero hd he0, fun p σ => ?_⟩
  have := (hk'.mono bot_le).mul (((zFrame_iff (g.etale hy)).mp hz p σ).mul (hf'.mono bot_le))
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← hf.rho_comm,
      ← Matrix.mul_assoc, he, Matrix.one_mul] at this
  rwa [Int.cast_mul, mul_smul]

/-! ## Universal containment and periods, given an envelope -/

namespace Envelope

variable {Q : Pred K}

def power (E : Envelope Q) (N : ℕ) : Sys K (Σ _ : Fin N, E.idx) :=
  RSys.iSum fun _ => E.obj

lemma lift_single (E : Envelope Q) (hx : Q X) (i : n) :
    ∃ f, X.IsHom E.obj f ∧ E.row * f = single () i 1 := by
  apply E.lift hx
  exact isRationalPoint_matrix_iff_range.mpr ⟨single () i 1, by simp⟩

lemma embed (E : Envelope Q) (hx : Q X) {N : ℕ} (hN : Fintype.card n ≤ N) :
    ∃ f, X.IsHom (E.power N) f ∧ Injective f.mulVec := by
  cases isEmpty_or_nonempty n
  · exact ⟨0, X.isHom_zero _, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨e⟩ : Nonempty (n ↪ Fin N) := Embedding.nonempty_of_card_le (by simpa)
  choose f hf hr using fun j => E.lift_single hx (invFun e j)
  refine ⟨blockRows (m := fun _ => E.idx) f, RSys.isHom_blockRows_iff.mpr hf, ?_⟩
  intro x y he
  funext i
  have h : f (e i) *ᵥ x = f (e i) *ᵥ y := funext fun k => congrFun he ⟨e i, k⟩
  have hh := congrFun (congrArg E.row.mulVec h) ()
  simpa [hr, leftInverse_invFun e.injective i, single_mulVec] using hh

lemma power_mem (E : Envelope (Restricted P ℓ U)) (h : RSys.Pred.TensorClosed P) (N) :
    Restricted P ℓ U (E.power N) := Restricted.iSum h (fun _ => E.mem)

end Envelope

lemma Good.universal [NumberField K] (g : Good P) (coef : CoefficientBound) (env : Envelopes)
    (ℓ : Nat.Primes) (S : Ramification K) (Θ) (N : ℕ) :
    Universal P ℓ S Θ N := by
  obtain ⟨V, hfin, hV⟩ := coef K P g ℓ S Θ N
  obtain ⟨E⟩ := env K _ (g.forT ℓ S) ℓ V hfin
  exact ⟨.of _, E.power N, (E.power_mem (g.forT ℓ S).toTensorClosed N).1,
    fun hn _ hx => E.embed (hV hn hx) hn⟩

/-- Analogous to period ring monotonicity in Groups.RSys.Period,
but for containment in a linear space. -/
private lemma periods_aux {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    {f g : Matrix b a ℂ} (hf : IsRationalPoint K f) (hi : Injective f.mulVec)
    (hg : IsRationalPoint K g) {X : Matrix a a ℂ} {Y : Matrix b b ℂ}
    (e : f * X = Y * g) {V : Submodule K ℂ} (hy : ∀ i j, Y i j ∈ V) (i j) :
    X i j ∈ V := by
  obtain ⟨u, hu, he⟩ := hf.exists_leftInverse hi
  obtain ⟨u, rfl⟩ := isRationalPoint_matrix_iff_range.mp hu
  obtain ⟨g, rfl⟩ := isRationalPoint_matrix_iff_range.mp hg
  rw [← Matrix.one_mul X, ← he, Matrix.mul_assoc, e]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine sum_mem fun x _ => V.smul_mem (u i x) (sum_mem fun y _ => ?_)
  rw [mul_comm]
  exact V.smul_mem (g y j) (hy x y)

lemma Universal.periods {S : Ramification K} {Θ} {N : ℕ}
    (h : Universal P ℓ S Θ N) : CommonPeriodSpace P ℓ S Θ N := by
  obtain ⟨a, A, -, hA⟩ := h
  let t := Set.range (uncurry A.P.val) ∪ Set.range (uncurry (A.P⁻¹).val)
  have ht : t.Finite := (Set.finite_range _).union (Set.finite_range _)
  refine ⟨Submodule.span K t, FiniteDimensional.span_of_finite _ ht, ?_⟩
  intro b _ _ hb B hB i j
  obtain ⟨f, hf, hi⟩ := hA hb B hB
  have hr := hf.rat.of_rat K
  constructor
  · exact periods_aux hf.rat_dR ((B.minj_dR A).mpr hi) hr (B.dR_comm A f)
      (fun _ _ => Submodule.subset_span (Or.inl ⟨(_, _), rfl⟩)) i j
  · exact periods_aux hr hi hf.rat_dR (B.dR_comm_inv A f)
      (fun _ _ => Submodule.subset_span (Or.inr ⟨(_, _), rfl⟩)) i j

/-! ## Canonical integral operations from an envelope -/

namespace Envelope

variable {Q : Pred K} (E : Envelope Q)

/-- A fixed finite set of samples, for the extraction of a coefficient. -/
def samples (p : Nat.Primes) (s : E.idx) : Finset (GK K) := (E.full p s).choose

def extract (p : Nat.Primes) (s : E.idx) (σ : GK K) : ℂ :=
  stdEmbInt p.val ((E.full p s).choose_spec.choose σ)

lemma extract_mem (p s σ) : E.extract p s σ ∈ Zp p := ⟨_, rfl⟩

def localOp (p : Nat.Primes) (X : Sys K n) (s : E.idx) : Matrix n n ℂ :=
  ∑ σ ∈ E.samples p s, E.extract p s σ • (X.rho p σ).val

lemma localOp_comm (p s) {f : Matrix m n ℂ} (hf : X.IsHom Y f) :
    f * E.localOp p X s = E.localOp p Y s * f := by
  simp only [localOp, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, hf.rho_comm]

lemma row_localOp (p s) : E.row * E.localOp p E.obj s = single () s 1 := by
  simp only [localOp, Matrix.mul_sum, Matrix.mul_smul]
  exact (E.full p s).choose_spec.choose_spec

lemma localOp_apply (p s) {f : Matrix E.idx n ℂ} {i} (hf : X.IsHom E.obj f)
    (hr : E.row * f = single () i 1) (j : n) :
    E.localOp p X s i j = f s j := by
  have e : single () i (1 : ℂ) * E.localOp p X s = single () s (1 : ℂ) * f := by
    rw [← hr, Matrix.mul_assoc, E.localOp_comm p s hf, ← Matrix.mul_assoc, E.row_localOp]
  simpa [Matrix.mul_apply, single] using congrArg (fun M => M () j) e

/-- Operators (natural endomorphisms of the fiber functor; on Q they
are independent of the prime and choices of extraction data).
Using the prime 2 for the definition. -/
def op (X : Sys K n) (s : E.idx) : Matrix n n ℂ :=
  E.localOp ⟨2, Nat.prime_two⟩ X s

lemma op_apply (s) {f : Matrix E.idx n ℂ} {i} (hf : X.IsHom E.obj f)
    (hr : E.row * f = single () i 1) (j : n) :
    E.op X s i j = f s j := E.localOp_apply _ s hf hr j

lemma comm (s) {f : Matrix m n ℂ} (hf : X.IsHom Y f) :
    f * E.op X s = E.op Y s * f := E.localOp_comm _ s hf

lemma eq_localOp (hx : Q X) (p s) : E.op X s = E.localOp p X s := by
  ext i j
  obtain ⟨f, hf, hr⟩ := E.lift_single hx i
  exact (E.op_apply s hf hr j).trans (E.localOp_apply p s hf hr j).symm

lemma op_rat (hx : Q X) (s) : IsRationalPoint ℚ (E.op X s) := by
  refine isRationalPoint_matrix_iff.mpr fun i j => ?_
  obtain ⟨f, hf, hr⟩ := E.lift_single hx i
  rw [E.op_apply s hf hr]
  exact isRationalPoint_matrix_iff.mp hf.rat s j

lemma op_int (hx : Q X) (et : X.Etale) (hz : X.ZFrame) (s) : Over ⊥ (E.op X s) := by
  refine over_int (E.op_rat hx s) fun p => ?_
  rw [E.eq_localOp hx p s]
  exact Over.sum fun σ _ =>
    Over.csmul (E.extract_mem p s σ) ((zFrame_iff et).mp hz p σ)

/-- Universal Galois coefficients. -/
def coeff (p : Nat.Primes) (σ : GK K) (s : E.idx) : ℂ :=
  (E.row * (E.obj.rho p σ).val) () s

lemma expansion (hx : Q X) (p σ) : (X.rho p σ).val = ∑ s, E.coeff p σ s • E.op X s := by
  ext i j
  obtain ⟨f, hf, hr⟩ := E.lift_single hx i
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E.op_apply _ hf hr]
  symm
  apply Eq.trans (b := ((E.row * (E.obj.rho p σ).val) * f) () j)
  · rw [Matrix.mul_apply]; rfl
  rw [Matrix.mul_assoc, ← hf.rho_comm, ← Matrix.mul_assoc, hr]
  simp [Matrix.mul_apply, single]

lemma intertwines (hx : Q X) (hy : Q Y) {f : Matrix m n ℂ}
    (h : ∀ s, f * E.op X s = E.op Y s * f) (p σ) :
    f * (X.rho p σ).val = (Y.rho p σ).val * f := by
  rw [E.expansion hx, E.expansion hy]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, h]

lemma opSpan_eq (hx : Q X) (p) :
    Submodule.span ℂ (Set.range (E.op X)) =
      Submodule.span ℂ (Set.range (fun σ => (X.rho p σ).val)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s => ?_)
    rw [E.eq_localOp hx p s]
    exact Submodule.sum_mem _ fun σ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun σ => ?_)
    rw [E.expansion hx]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end Envelope

end OAI.NumberTheory.Transcendence.MumfordTate.H
