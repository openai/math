module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExceptionSpec
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExQuad
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# Split pencils and assembly of Shafarevich exceptions

Affine determinant roots, diagonalization and descent. Used for the
two quadrics exception in cor:H-CI.

Also assembles the Exceptions input for this corollary.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex.Pair

open Matrix

variable {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L] {m : ℕ}

/-- Affine pencil parameter for determinant roots. -/
def root (r : R) : Fin 2 → R := ![r, -1]

section

open Polynomial

def affineM (Q : Pencil m K) : Mat m K[X] :=
  comb (castP C Q) (root X)

lemma affineM_eq (Q : Pencil m K) :
    affineM Q = (X : K[X]) • (Q 0).map C - (Q 1).map C := by
  simp [affineM, comb, root, castP, sub_eq_add_neg]

lemma affine_deg {Q : Pencil m K} (hd : (Q 0).det ≠ 0) :
    (affineM Q).det.natDegree = Fintype.card (Ind m) := by
  let B := (Q 0)⁻¹ * Q 1
  have e : Q 0 * B = Q 1 :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)
  have c : Matrix.scalar (Ind m) (X : K[X]) = (X : K[X]) • 1 := by
    ext; simp [Matrix.scalar_apply, diagonal_apply, one_apply]
  have t : affineM Q = C.mapMatrix (Q 0) * B.charmatrix := by
    rw [charmatrix, c, mul_sub, Matrix.mul_smul, mul_one, ← _root_.map_mul, e, affineM_eq]; rfl
  rw [t, det_mul, ← RingHom.map_det, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hd)]
  exact B.charpoly_natDegree_eq_dim

lemma affine_eval (Q : Pencil m K) (a : K →+* L) (t : L) :
    (eval₂RingHom a t).mapMatrix (affineM Q) = comb (castP a Q) (root t) := by
  ext; simp [affineM_eq, comb, root, castP, sub_eq_add_neg]
  exact mul_comm ..

lemma roots_aux {Q : Pencil m K} (h : Regular Q) (hd : (Q 0).det ≠ 0)
    (a : K →+* L) (hs : ((affineM Q).det.map a).Splits) :
    ∃ r : Ind m → L, Function.Injective r ∧
      ∀ i, (comb (castP a Q) (root (r i))).det = 0 := by
  classical
  let p := (affineM Q).det.map a
  have d := (natDegree_map_eq_of_injective a.injective _).trans (affine_deg hd)
  have pn : p ≠ 0 := ne_zero_of_natDegree_gt (d.symm ▸ Fintype.card_pos)
  have nd : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot pn]
    simp only [IsRoot.def, p, derivative_map, eval_map]
    rintro ⟨e, f⟩
    refine (h.map a).simple (i := 0) ?_ _ _ derivative' (affine_eval Q a t) ?_ e f
    · change -1 ≠ (0 : L); simp
    · ext
      simp [affineM_eq, castP]

  let s : Finset L := ⟨_, nd⟩
  let σ : Ind m ≃ s := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    exact d.symm.trans hs.natDegree_eq_card_roots)
  refine ⟨_, Subtype.val_injective.comp σ.injective, fun i => ?_⟩
  have z := (mem_roots pn).mp (σ i).2
  rw [← affine_eval, ← RingHom.map_det]
  exact (eval_map a _).symm.trans z

lemma splitting [CharZero K] {Q : Pencil m K} (h : Regular Q) (hd : (Q 0).det ≠ 0) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (_ : FiniteDimensional K T) (_ : IsGalois K T)
      (r : Ind m → T), Function.Injective r ∧
      ∀ i, (comb (castP (algebraMap K T) Q) (root (r i))).det = 0 :=
  ⟨(affineM Q).det.SplittingField, inferInstance, inferInstance, inferInstance, ⟨⟩,
    roots_aux h hd _ (SplittingField.splits _)⟩

end

/-! ## Diagonalization -/

def ray (r : R) : Fin 2 → R := ![1, r]

def diag (r b : Ind m → R) : Pencil m R :=
  fun i => diagonal fun j => b j * ray (r j) i

lemma castP_diag (a : R →+* S) (r b : Ind m → R) :
    castP a (diag r b) = diag (a ∘ r) (a ∘ b) := by
  ext i j k; fin_cases i <;> simp [castP, diag, diagonal_apply, ray, apply_ite a]

lemma diag_zero (r b : Ind m → R) : diag r b 0 = diagonal b := by simp [diag, ray]

lemma transform_entry (P M : Mat m R) (i j) :
    transform P M i j = P.col i ⬝ᵥ M *ᵥ P.col j := by
  rw [transform, mul_assoc]; rfl

def Diagonalizes (Q : Pencil m K) (r b : Ind m → K) : Prop :=
  ∃ P, pull P Q = diag r b

lemma diagonalizes {Q : Pencil m K} (h : Regular Q)
    {r : Ind m → K} (hr : Function.Injective r)
    (hd : ∀ i, (comb Q (root (r i))).det = 0) :
    ∃ b, (∀ j, b j ≠ 0) ∧ Diagonalizes Q r b := by
  choose x hx ex using fun i => exists_mulVec_eq_zero_iff.mpr (hd i)
  let b i := x i ⬝ᵥ Q 0 *ᵥ x i
  have bn (i) : b i ≠ 0 :=
    h.nonisotropic (by change -1 ≠ (0:K); simp) (hx i) (ex i)
  have ev (i j) :
      x i ⬝ᵥ Q 1 *ᵥ x j = r j * (x i ⬝ᵥ Q 0 *ᵥ x j) := by
    have := ex j
    simp [comb_vec, root, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [← this, dotProduct_smul]; rfl
  have off {i j} (ne : i ≠ j) : x i ⬝ᵥ Q 0 *ᵥ x j = 0 :=
    by_contra fun hn => ne <| hr <| mul_right_cancel₀ hn (by
      rw [← ev, dot_comm (h.symm 0), ← ev, dot_comm (h.symm 1)])

  let P := (Matrix.of x)ᵀ
  have eq k : transform P (Q k) = diag r b k := by
    ext i j
    rw [transform_entry, diag, diagonal_apply]
    change x i ⬝ᵥ Q k *ᵥ x j = _
    split
    · next e =>
      subst j
      fin_cases k <;> simp [ray, b, ev, mul_comm]
    · next ne =>
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · exact off ne
      · rw [ev, off ne, mul_zero]
  have dn : (transform P (Q 0)).det ≠ 0 := by
    simp [eq, diag_zero, det_diagonal, Finset.prod_ne_zero_iff, bn]
  exact ⟨_, bn, GeneralLinearGroup.mkOfDetNeZero P (fun e =>
    dn (by rw [det_transform, e]; simp)), funext eq⟩

def diagGL (s : Ind m → K) (hs : ∀ i, s i ≠ 0) : GL (Ind m) K :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal s)
    (by simp [det_diagonal, Finset.prod_ne_zero_iff, hs])

lemma pull_diagGL (r b s : Ind m → K) (hs : ∀ i, s i ≠ 0) :
    pull (diagGL s hs) (diag r b) = diag r (fun i => s i ^ 2 * b i) := by
  funext k
  change transform (diagonal s) (diagonal _) = diagonal _
  rw [transform, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  ring

lemma Diagonalizes.rescale {Q : Pencil m K} {r b} (e : Diagonalizes Q r b)
    (s : Ind m → K) (hs : ∀ i, s i ≠ 0) :
    Diagonalizes Q r (fun i => s i ^ 2 * b i) := by
  obtain ⟨P, hP⟩ := e
  exact ⟨P * diagGL s hs, by rw [pull_mul, hP, pull_diagGL]⟩

/-! ## Finite ambiguity and descent -/

lemma entries {r b : Ind m → K} (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0)
    {P} (e : pull P (diag r b) = diag r b) (i j) :
    P.val i j ∈ ({0, 1, -1} : Set K) := by
  have e0 : P.valᵀ * diagonal b * P.val = diagonal b := by
    rw [← diag_zero r b]
    exact congrFun e 0
  have e1 : P.valᵀ * (diagonal b * diagonal r) * P.val = diagonal b * diagonal r := by
    rw [diagonal_mul_diagonal]
    exact congrFun e 1
  have u : IsUnit (P.valᵀ * diagonal b) :=
    ((isUnit_transpose _).mpr (Units.isUnit P)).mul ((diagGL b hb).isUnit)
  have c : diagonal r * P.val = P.val * diagonal r := by
    apply u.mul_right_inj.mp
    rw [← mul_assoc _ P.val, e0, ← e1, ← mul_assoc, mul_assoc P.valᵀ]

  have off {i j} (ne : i ≠ j) : P.val i j = 0 := by
    have eq := congrArg (fun M => M i j) c
    rw [diagonal_mul, mul_diagonal, mul_comm _ (r j)] at eq
    exact of_not_not fun hn => ne (hr (mul_right_cancel₀ hn eq))
  by_cases ne : i ≠ j
  · simp [off ne]
  obtain rfl := not_ne_iff.mp ne
  have d := congrArg (fun M => M i i) e0
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by
    rw [off ne, mul_zero]), mul_diagonal, transpose_apply, diagonal_apply_eq] at d
  right
  apply sq_eq_one_iff.mp
  apply mul_right_cancel₀ (hb i)
  linear_combination d

lemma finite_pull {r b : Ind m → K} (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0)
    (F : Pencil m K) :
    Set.Finite {P | pull P (diag r b) = F} := by
  by_cases h : ∃ P, pull P (diag r b) = F
  swap
  · push Not at h
    simp [h]
  obtain ⟨A, rfl⟩ := h
  have hs : Set.Finite {f : Ind m → Ind m → K | ∀ i j, f i j ∈ ({0, 1, -1} : Set K)} :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => by simp
  let g (P : GL (Ind m) K) i j := (P * A⁻¹).val i j
  have inj : Function.Injective g := fun _ _ e =>
    mul_right_cancel (Units.ext <| Matrix.ext fun i j => congrFun (congrFun e i) j)
  refine (hs.preimage inj.injOn).subset ?_
  intro P (he : pull P _ = _)
  exact entries hr hb (P := P * A⁻¹)
    (by rw [pull_mul, he, ← pull_mul, mul_inv_cancel, pull_one])

section

variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

lemma fixed_gl {I : Type} [Fintype I] [DecidableEq I] (A : GL I L)
    (h : ∀ σ : Gal(L/K), GeneralLinearGroup.map σ.toAlgHom.toRingHom A = A) :
    ∃ B, GeneralLinearGroup.map (algebraMap K L) B = A := by
  have aux i j : ∃ x, algebraMap K L x = A.val i j :=
    (IsGalois.mem_bot_iff_fixed (F := K) _).mpr fun σ =>
      congrArg (fun M => M.val i j) (h σ)
  choose b hb using aux
  have e : (algebraMap K L).mapMatrix (.of b) = A.val := Matrix.ext hb
  have d : (Matrix.of b).det ≠ 0 := by
    rw [← map_ne_zero (algebraMap K L), RingHom.map_det, e]
    exact (GeneralLinearGroup.det A).ne_zero
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ d, Units.ext e⟩

lemma stable_of_diagonal {Q : ℕ → Pencil m K} {r b : Ind m → L}
    (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0)
    (h : ∀ n, Diagonalizes (castP (algebraMap K L) (Q n)) r b) :
    Stable (fun i j => ∃ P, pull P (Q j) = Q i) := by
  choose A hA using h
  let a (σ : Gal(L/K)) := σ.toAlgHom.toRingHom
  let g n σ := (A n)⁻¹ * GeneralLinearGroup.map (a σ) (A n)

  have finite : (Set.range g).Finite := by
    refine (Set.Finite.pi' fun σ => finite_pull hr hb (castP (a σ) (diag r b))).subset ?_
    rintro _ ⟨n, rfl⟩ σ
    have eq : (a σ).comp (algebraMap K L) = algebraMap K L := RingHom.ext fun x => σ.commutes x
    change pull (_ * _) _ = _
    rw [← hA n, ← pull_mul, mul_inv_cancel_left, castP_pull, ← castP_comp, eq]
  apply (Stable.finite_range g finite).mono
  intro i j e
  have fixed (σ : Gal(L/K)) :
      GeneralLinearGroup.map (a σ) (A j * (A i)⁻¹) = A j * (A i)⁻¹ := by
    rw [_root_.map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ← inv_mul_eq_iff_eq_mul]
    exact congrFun e.symm σ
  obtain ⟨P, hP⟩ := fixed_gl _ fixed
  refine ⟨P, castP_injective (algebraMap K L).injective ?_⟩
  rw [castP_pull, hP, pull_mul, hA, ← hA i, ← pull_mul, mul_inv_cancel, pull_one]

end

/-! ## Local calculation

Suppose a diagonalized pencil has a good model, over a field with
nonarchimedean place. How restricted are the coefficients? In diagonal
coordinates of the model, the j-th diagonal coefficients are a scalar bⱼ
times the pair

  A * (1, rⱼ)

for a 2-by-2 matrix A. Let u(rⱼ) be the perpendicular pair.
Normalize the diagonalizing basis vectors to be primitive. Assume A is
primitive too, and the rⱼ are integral with distinct residues. Then:

1. Each u(rⱼ) is primitive. Otherwise, since u(t) reduces to a nonzero
   linear expression, all the other u(rₖ) reduce to the same projective
   point; at least two of these. But each vector k is in the kernel for
   u(rₖ). By `Regular.cross` the bilinear values between two of these
   vectors cannot all vanish mod v; a contradiction to diagonality.
2. Each bⱼ must be a unit: the pair of coefficients is integral and
   primitive by `Regular`, since this column is nonzero in the reduced
   kernel.

We deduce that before normalizing the basis vectors, every bⱼ is
a square times a unit.
-/

def cov (A : Matrix (Fin 2) (Fin 2) R) (t : R) : Fin 2 → R :=
  ![A 1 0 + t * A 1 1, -(A 0 0 + t * A 0 1)]

lemma cast_cov (a : R →+* S) (A) (t : R) :
    a ∘ cov A t = cov (A.map a) (a t) := by
  funext i; fin_cases i <;> simp [cov]

lemma no_drop {A : Matrix (Fin 2) (Fin 2) K} (ha : A ≠ 0)
    {Q : Pencil m K} (h : Regular Q) {r : Ind m → K} (hr : Function.Injective r)
    {x : Ind m → Ind m → K} (hx : ∀ j, x j ≠ 0)
    (hk : ∀ j, comb Q (cov A (r j)) *ᵥ x j = 0)
    (ho : ∀ j k, j ≠ k → ∀ i, x j ⬝ᵥ Q i *ᵥ x k = 0)
    (j) : cov A (r j) ≠ 0 := by
  intro g
  have hz (i) : A i 0 + r j * A i 1 = 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact neg_eq_zero.mp (congrFun g 1)
    · exact congrFun g 0
  let w := ![A 1 1, -A 0 1]
  have hw : w ≠ 0 := by
    intro e
    have z (i) : A i 1 = 0 := by
      fin_cases i
      · simpa [w] using congrFun e 1
      · exact congrFun e 0
    refine ha (Matrix.ext fun i j => ?_)
    fin_cases j
    · simpa [z] using hz i
    · exact z i
  have ew {k} (ne : k ≠ j) : comb Q w *ᵥ x k = 0 := by
    have e : cov A (r k) = (r k - r j) • w := by
      funext i; fin_cases i <;> simp [cov, w]
      · linear_combination hz 1
      · linear_combination -hz 0
    have hn : r k - r j ≠ 0 := sub_ne_zero.mpr (hr.ne ne)
    rw [← smul_eq_zero_iff_right hn]
    simpa only [e, comb_vec, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] using hk k
  have card : 1 < (Finset.univ.erase j).card := by simp [Ind]
  obtain ⟨k, l, hk, hl, ne⟩ := Finset.one_lt_card_iff.mp card
  obtain ⟨i, hi⟩ := exists_rev hw
  exact h.cross hi (hx k) (hx l) (ew (Finset.mem_erase.mp hk).1)
    (ew (Finset.mem_erase.mp hl).1) (ho k l ne i)

section
variable {Q : Pencil m K} {r b : Ind m → K} {P : GL (Ind m) K}
    {A : GL (Fin 2) K}
    (e : pull P Q = tilt A (diag r b))
include e

lemma entries' (i j k) :
    P.val.col j ⬝ᵥ Q i *ᵥ P.val.col k =
      if j = k then b j * (A.val i 0 + r j * A.val i 1) else 0 := by
  rw [← transform_entry]
  change pull P Q i j k = _
  rw [e]
  simp [tilt, comb, diag, diagonal_apply, ray]
  split <;> ring

lemma kernel_cov (k) :
    comb Q (cov A.val (r k)) *ᵥ P.val.col k = 0 := by
  apply mulVec_injective_of_isUnit ((isUnit_transpose _).mpr (Units.isUnit P))
  rw [mulVec_zero]
  funext j
  change P.val.col j ⬝ᵥ _ = 0
  rw [comb_vec, dotProduct_add, dotProduct_smul, dotProduct_smul, entries' e, entries' e]
  split
  · next eq => subst j; simp [cov]; ring
  · simp

end

open Arith Filter

variable [NumberField K] {v : FinPlace K}

lemma unit_of_red {x : Op v} (h : red v x ≠ 0) : ‖incl v x‖ = 1 :=
  Local.isUnit_iff_norm.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)

lemma red_unit {x : Op v} (h : ‖incl v x‖ = 1) : red v x ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (Local.isUnit_iff_norm.mpr h)

lemma incl_inj (v : FinPlace K) : Function.Injective (incl v) :=
  Subtype.val_injective

lemma norm_coeff
    {Q : Pencil m (Op v)} (h : Regular (castP (red v) Q))
    {r : Ind m → Op v} (hr : Function.Injective (red v ∘ r))
    {P : GL (Ind m) (Cp v)}
    {x : Ind m → Ind m → Op v} (hx : ∀ j, red v ∘ x j ≠ 0)
    (hp : ∀ j, incl v ∘ x j = P.val.col j)
    {A} (ha : Peak A 1) {b}
    (e : pull P (castP (incl v) Q) = tilt A (diag (incl v ∘ r) b))
    (k : Ind m) : ‖b k‖ = 1 := by
  let B : Matrix (Fin 2) (Fin 2) (Op v) :=
    .of fun i j => ⟨_, Local.mem_integers.mpr (ha.1 i j)⟩
  have nz : B.map (red v) ≠ 0 :=
    have ⟨i, j, hij⟩ := ha.2
    fun eq => red_unit (x := B i j) hij (congrArg (fun M => M i j) eq)
  have ker (j) : comb Q (cov B (r j)) *ᵥ x j = 0 := by
    apply (incl_inj v).comp_left
    dsimp only
    rw [← cast_mulVec, map_comb, cast_cov, hp, show B.map (incl v) = A.val from rfl]
    exact (kernel_cov e j).trans (funext fun _ => (map_zero _).symm)
  have rk j := cast_kernel (red v) (ker j)
  simp_rw [cast_cov] at rk

  obtain ⟨i, hi⟩ := exists_rev (no_drop nz h hr hx rk (by
    intro j l ne i
    have w : x j ⬝ᵥ Q i *ᵥ x l = 0 := by
      apply incl_inj
      rw [← cast_dot, hp, hp, entries' e, ite_eq_right ne, map_zero]
    rw [cast_dot, w, map_zero]) k)
  have u : ‖incl v (x k ⬝ᵥ Q i *ᵥ x k)‖ = 1 := unit_of_red (by
    rw [← cast_dot]
    exact h.nonisotropic hi (hx k) (rk k))
  have u' : ‖incl v (B i 0 + r k * B i 1)‖ = 1 := unit_of_red (by
    rw [map_add, _root_.map_mul]
    fin_cases i
    · exact fun he => hi (neg_eq_zero.mpr he)
    · exact hi)
  rw [← cast_dot, hp, entries' e, ite_eq_left rfl, norm_mul] at u
  rw [map_add, _root_.map_mul] at u'
  change ‖A.val i 0 + (incl v ∘ r) k * A.val i 1‖ = 1 at u'
  rwa [u', mul_one] at u

lemma primitive (P : GL (Ind m) (Cp v)) (j) :
    ∃ s : Cp v, ∃ x : Ind m → Op v, s ≠ 0 ∧ red v ∘ x ≠ 0 ∧
      ∀ i, incl v (x i) = P.val i j * s := by
  obtain ⟨l, h⟩ := Finite.exists_max (fun i => ‖P.val i j‖)
  have hn : P.val l j ≠ 0 := by
    intro g
    exact (GeneralLinearGroup.det P).ne_zero (det_eq_zero_of_column_eq_zero j fun i =>
      by simpa [g] using h i)
  have hp := norm_pos_iff.mpr hn
  let x (i) : Op v := ⟨P.val i j * (P.val l j)⁻¹, Local.mem_integers.mpr (by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hp]; exact h i)⟩
  refine ⟨_, x, inv_ne_zero hn, fun e => red_unit ?_ (congrFun e l), fun _ => rfl⟩
  change ‖P.val l j * (P.val l j)⁻¹‖ = 1
  rw [mul_inv_cancel₀ hn, norm_one]

def SqGood (x : K) (v : FinPlace K) : Prop := ∃ s, ‖s ^ 2 * embed v x‖ = 1

def Separate (r : Ind m → K) (v : FinPlace K) : Prop :=
  ∃ t : Ind m → Op v, incl v ∘ t = embed v ∘ r ∧ Function.Injective (red v ∘ t)

lemma Model.good {Q : Pencil m K} (h : Model Q v 1) {r b}
    (e : Diagonalizes Q r b) (hr : Separate r v) (k) :
    SqGood (b k) v := by
  obtain ⟨M, hM, P, A, g, hA⟩ := h

  obtain ⟨D, hD⟩ := e
  obtain ⟨t, ht, hi⟩ := hr
  let U := P * GeneralLinearGroup.map (embed v) D
  choose s x hs hx hU using primitive U
  refine ⟨_, norm_coeff (P := U * diagGL s hs)
    (b := fun i => s i ^ 2 * embed v (b i)) hM hi hx ?_ hA ?_ k⟩
  · intro j; funext i
    change incl v (x j i) = (U.val * diagonal s) i j
    rw [hU, mul_diagonal]
  · rw [pull_mul, pull_mul, g, ← tilt_pull, ← castP_pull, hD, castP_diag,
      ← tilt_pull, pull_diagGL, ht]
    rfl

lemma separate {r : Ind m → K} (hr : Function.Injective r) :
    ∀ᶠ v in cofinite, Separate r v := by
  filter_upwards [eventually_all.mpr fun i => eventual_le (r i),
    eventually_all.mpr fun p : {p : Ind m × Ind m // p.1 ≠ p.2} =>
      eventual_one (sub_ne_zero.mpr (hr.ne p.2))] with v le h
  let t (i) : Op v := ⟨_, Local.mem_integers.mpr (le i)⟩
  refine ⟨t, rfl, fun i j e => of_not_not fun ne => red_unit (x := t i - t j) ?_ ?_⟩
  · have := h ⟨⟨i, j⟩, ne⟩
    rw [map_sub] at this ⊢
    exact this
  · rw [map_sub]; exact sub_eq_zero.mpr e

lemma model_extend [NumberField L] {Q : Pencil m K} (a : K →+* L) {w : FinPlace L}
    (hw : w.comap a = v) (h : Model Q v 1) : Model (castP a Q) w 1 := by
  let g : Cp v →+* Cp w := Place.map a (FinPlace.over hw)
  have hg : Isometry g := Place.map_isometry _ _
  obtain ⟨M, hM, P, A, e, hA⟩ := h
  refine ⟨castP (Local.mapInt g hg) M, hM.map (Local.mapRes g hg),
    GeneralLinearGroup.map g P, GeneralLinearGroup.map g A, ?_, ?_⟩
  · have t : (embed w).comp a = g.comp (embed v) :=
      RingHom.ext fun x => (Place.map_algebraMap _ (FinPlace.over hw) x).symm
    rw [← castP_comp (embed w), t, castP_comp g, ← castP_tilt, ← e, castP_pull]
    rfl
  · have t (i j) : ‖(GeneralLinearGroup.map g A).val i j‖ = ‖A.val i j‖ :=
      Place.norm_map _ (FinPlace.over hw) _
    simpa only [Peak, t] using hA

/-! ## Square classes and conclusion -/

def unary (x : R) : Matrix Unit Unit R := .of fun _ _ => x

omit [CommRing R] in
lemma unary_symm (x : R) : (unary x).IsSymm := rfl

lemma unary_det (x : R) : (unary x).det = x := Matrix.det_unique _

lemma unary_good {x : K} (h : SqGood x v) : Unimodular (unary x) v := by
  obtain ⟨s, hs⟩ := h
  let Q := (unary x).map (embed v)
  have t : ‖(transform (unary s) Q).det‖ = 1 := by
    rw [det_transform, unary_det, Matrix.det_unique]
    exact hs
  refine ⟨unary s, fun i j => ?_, t⟩
  rw [Matrix.det_unique] at t
  exact t.le

omit [NumberField K] in
lemma unary_congr {x y : K} (h : Congr (unary x) (unary y)) :
    ∃ s, s ≠ 0 ∧ s ^ 2 * x = y := by
  obtain ⟨P, e⟩ := h
  apply_fun det at e
  rw [det_transform, unary_det, unary_det] at e
  exact ⟨_, (GeneralLinearGroup.det P).ne_zero, e⟩

variable [Gauge.MinkowskiLaws.{0, 0}]

lemma stable_square {I : Type} [Finite I] (b : ℕ → I → K)
    (hb : ∀ n i, b n i ≠ 0) (hg : ∀ᶠ v in cofinite, ∀ n i, SqGood (b n i) v) :
    Stable (fun n m => ∀ i, ∃ s, s ≠ 0 ∧ s ^ 2 * b n i = b m i) := by
  obtain ⟨T, ht, code, e⟩ := finite_form (fun p : ℕ × I => unary (b p.1 p.2))
    (fun _ => unary_symm _) (fun p => by rw [unary_det]; exact hb _ _)
    (hg.mono fun v hv p => unary_good (hv _ _))
  exact (Stable.finite_range (fun n i => code (n, i)) (Set.toFinite _)).mono
    fun n m h i => unary_congr (e (n, i) (m, i) (congrFun h i))

lemma fixed : FixedCase m K := by
  intro Q₀ h₀ d Q h t u
  obtain ⟨L, f, a, fin, gal, r, hr, g⟩ := splitting h₀ d
  let l := algebraMap K L
  choose b hb e using fun n => diagonalizes ((h n).map l) hr
    (fun i => t n l _ (g i))

  have := NumberField.of_module_finite K L
  have sq : ∀ᶠ w in cofinite, ∀ n i, SqGood (b n i) w := by
    filter_upwards [(FinPlace.tendsto_comap l).eventually u, separate hr] with w hw sep n
    exact (model_extend l rfl (hw n)).good (e n) sep
  obtain ⟨φ, mono, k⟩ := stable_square b hb sq
  refine Stable.sub mono (stable_of_diagonal hr (hb (φ 0)) (fun n => ?_))
  choose s hs eq using k n 0
  rw [← funext eq]
  exact (e _).rescale s hs

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex.Pair

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

open Arith Ex

/-- Recover Shafarevich finiteness for all exceptional formats from
non-exceptional finiteness. -/
public theorem Exceptions.assemblyStep [EquationTests] [Gauge.MinkowskiLaws.{0, 0}] : Exceptions := by
  constructor
  intro K _ _ h P hm
  by_cases e : P.Exceptional
  swap
  · exact h P hm e
  rcases P with ⟨m, r, d, hd⟩
  simp only [Format.Exceptional] at e
  change 0 < m at hm
  rcases e with ⟨rfl|rfl, g⟩|⟨rfl, g, -⟩
  · obtain rfl := funext g
    exact (fin_iff hm).mp quad_fin
  · obtain rfl := funext g
    exact Pair.of_fixed hm h Pair.fixed
  · obtain rfl := funext g
    exact (fin_iff hm).mp (hyp_fin (d := ⟨3, by decide⟩) h (by decide))

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
