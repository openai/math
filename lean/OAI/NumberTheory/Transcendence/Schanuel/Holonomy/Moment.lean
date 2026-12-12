module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Comparison
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Logarithm and moment projection

There is a degree-preserving projection at the de Rham level, selecting
pure powers of the first letter (times factorial). At the Betti level,
reference-basis loop words should map to moments of winding numbers.
To define an integral matrix we only prescribe this on an integral basis
of positive words; comparison makes the formula automatic on all products
and inverses. Thus we need no explicit Stirling coefficients.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open PolyAction

variable {p : Pole} {ι : Type} {n d : ℕ}

/-- The first letter as word. -/
def short (h : 1 ≤ n) : W n := ⟨[false], h⟩
@[simp] lemma len_short (h : 1 ≤ n) : len (short h) = 1 := rfl
lemma short_ne_empty (h : 1 ≤ n) : short h ≠ emptyW := by
  intro e
  have := congrArg len e
  simp [len, short, emptyW] at this

def wind (g : Loop p) : ℤ := bet p ℤ 1 g [false]

section
variable {x y z : p.C}

/-- Sole log-letter integral. -/
def logPath (q : πpath x y) : ℂ :=
  iteratedIntegral (q.map p.equiv) [poleForm p.punct false]

lemma hol_short (hn : 1 ≤ n) (q : πpath x y) :
    (hol n q).val [false] = logPath q := by
  change (p.series n).app q _ = _
  rw [p.series_app, holonomy_apply _ _ (show (Bound.fin n).Allows [false].length from hn)]
  rfl

lemma logPath_trans (q : πpath x y) (r : πpath y z) :
    logPath (q.trans r) = logPath q + logPath r := by
  simp [logPath, single_trans]

@[simp] lemma logPath_refl : logPath (.refl x) = 0 := by simp [logPath]

lemma logPath_symm (q : πpath x y) : logPath q.symm = -logPath q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← logPath_trans]
  simp

lemma exp_logPath (q : πpath x y) :
    Complex.exp (logPath q) = p.z y / p.z x := by
  unfold logPath
  rw [exp_single_pole]
  have : p.punct false = 0 := by simp [Pole.punct]
  rw [this, sub_zero, sub_zero]
  rfl

end

lemma bet_single (R : Type*) [CommRing R] (hn : 1 ≤ n) (g : Loop p) :
    bet p R n g [false] = (wind g : R) := by
  rw [← map_bet p (Int.castRingHom R), Series.map_apply, wind,
    bet_def, bet_def, ← PathBasis.trunc_betti _ (show Bound.fin 1 ≤ .fin n by simpa) g,
    Series.trunc_apply]
  · rfl
  · exact le_rfl

lemma logPath_loop (g : Loop p) :
    logPath g = tatePeriod * wind g := by
  have h := p.basis.liftLoop_single (p.series 1) p.one
    (p.basis.betti ℂ 1 g) false
  rw [PathBasis.liftLoop_betti] at h
  rw [← hol_short le_rfl]
  refine h.trans ?_
  simp [p.basis_first le_rfl, ← bet_def, bet_single _ le_rfl]

lemma wind_mul (g h : Loop p) : wind (g*h) = wind g + wind h := by
  have : (wind (g*h) : ℂ) = (wind g : ℂ) + wind h := by
    apply mul_left_cancel₀ tatePeriod_ne_zero
    rw [mul_add, ← logPath_loop, ← logPath_loop, ← logPath_loop,
      FundamentalGroup.mul_def, logPath_trans, add_comm]
  exact_mod_cast this

lemma wind_one : wind (1 : Loop p) = 0 := by rw [wind, map_one]; simp

lemma wind_surj (p : Pole) : Function.Surjective (wind (p := p)) := by
  let f : Loop p →* Multiplicative ℤ := ⟨⟨fun g => .ofAdd (wind g), wind_one⟩, wind_mul⟩
  let g : Loop p := p.basis.gen _ false
  have e : (f g).toAdd = 1 := by
    change wind (p.basis.gen p.one false : Loop p) = 1
    simp [wind, bet_def]
  intro k
  refine ⟨g^k, ?_⟩
  change (f (g^k)).toAdd = _
  rw [map_zpow]
  simp [e]

namespace Dot

def log (u : Dot p) : ℂ := logPath u.path

lemma log_twist (u : Dot p) (g) :
    (u.twist g).log = u.log + tatePeriod * wind g := by
  rw [log, path_twist, logPath_trans, logPath_loop, add_comm]; rfl

@[simp] lemma log_one : log (1 : Dot p) = 0 := logPath_refl

lemma exp_log (u : Dot p) : Complex.exp u.log = u.z := by
  rw [log, exp_logPath, p.z_one, div_one]; rfl

lemma exists_log {x : ℂ} (h : Safe p (Complex.exp x)) :
    ∃ u : Dot p, u.log = x := by
  let u : Dot p := ⟨p.point (Complex.exp x), p.basis.refPath ..⟩
  have : Complex.exp x = Complex.exp u.log := by
    rw [exp_log]
    exact (p.z_point h).symm
  obtain ⟨m,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
  obtain ⟨g,rfl⟩ := wind_surj p m
  exact ⟨u.twist g, (u.log_twist g).trans ((congrArg _ (mul_comm _ _)).trans e.symm)⟩

end Dot

def Site.log (t : Site p ι) : ι → ℂ :=
  fun i => (t (i,true)).log - (t (i,false)).log

lemma logPath_thru (u v : Dot p) (g) :
    logPath (thru u v g) = tatePeriod * wind g + (v.log-u.log) := by
  rw [thru, logPath_trans, logPath_trans, logPath_symm, logPath_loop]
  unfold Dot.log; abel

lemma one_coeff (R : Type*) [CommRing R] :
    (1 : Words R n).coeff = Pi.single emptyW 1 := by
  ext ⟨w,hw⟩
  simp [Series.coeff_eq, Pi.single_apply, emptyW]

lemma cmp1_short_empty (u v : Dot p) (hn : 1 ≤ n) :
    (cmp1 n u v).val (short hn) emptyW = v.log - u.log := by
  have h := cmp1_bet n u v 1
  rw [map_one, one_coeff, mulVec_single_one] at h
  refine (congrFun h (short hn)).trans ?_
  rw [Series.coeff_eq, short, hol_short hn, logPath_thru, wind_one]
  simp

/-! ## de Rham -/

def monomialIndex (h : d ≤ n) : Mon ι d ↪ Ix n ι where
  toFun m i := ⟨List.replicate (m.val i) false, by
    simpa using (m.val.le_degree i).trans (m.le.trans h)⟩
  inj' := by
    intro m q e
    ext i
    simpa [len] using congrArg len (congrFun e i)

@[simp] lemma monomialIndex_len (h : d ≤ n) (m : Mon ι d) (i) :
    len (monomialIndex h m i) = m.val i := by simp [len, monomialIndex]

variable [Fintype ι]

@[simp] lemma deg_monomialIndex (h : d ≤ n) (m : Mon ι d) :
    deg (monomialIndex h m) = m.val.degree := by
  simp [deg, Finsupp.degree_eq_sum]

def fac (m : Mon ι d) : ℕ := ∏ i, (m.val i).factorial
lemma fac_pos (m : Mon ι d) : 0 < fac m := Finset.prod_pos fun _ _ => Nat.factorial_pos _

variable (ι) in
def deRhamMoment (K : Type*) [CommRing K] (h : d ≤ n) : Matrix (Mon ι d) (Ix n ι) K :=
  of fun m w => if monomialIndex h m = w then fac m else 0

section
variable {K L : Type*}

lemma map_deRhamMoment [CommRing K] [CommRing L] (φ : K →+* L) (h : d ≤ n) :
    (deRhamMoment ι K h).map φ = deRhamMoment ι L h := by
  ext; simp [deRhamMoment, apply_ite φ]

variable (ι K) in
lemma homog_deRhamMoment [CommRing K] (h : d ≤ n) :
    ShiftHomog (fun m => m.val.degree) (fun w => deg w) 0 (deRhamMoment ι K h) := by
  intro m w ne
  rw [deRhamMoment, of_apply, ite_eq_right]
  rintro rfl; simp at ne

variable [DecidableEq ι]

lemma deRhamMoment_mulVec [CommRing K] (h : d ≤ n) (v) (m) :
    (deRhamMoment ι K h *ᵥ v) m = fac m * v (monomialIndex h m) := by
  simp [deRhamMoment, mulVec, dotProduct]

variable (ι K) [Field K] [CharZero K]

lemma deRhamMoment_section (h : d ≤ n) :
    ∃ S : Matrix (Ix n ι) (Mon ι d) K, deRhamMoment ι K h * S = 1 ∧
      ShiftHomog (fun w => deg w) (fun m => m.val.degree) 0 S := by
  refine ⟨of fun w m => if monomialIndex h m = w then (fac m : K)⁻¹ else 0, ?_, ?_⟩
  · ext i j
    by_cases e : i = j
    · subst j
      simpa [mul_apply, deRhamMoment] using
        mul_inv_cancel₀ (show (fac i : K) ≠ 0 from Nat.cast_ne_zero.mpr (fac_pos i).ne')
    · simp [mul_apply, deRhamMoment, e]
  · intro w m ne
    rw [of_apply, ite_eq_right]
    rintro rfl; simp at ne

lemma deRhamMoment_surj (h : d ≤ n) : Function.Surjective (deRhamMoment ι K h).mulVec := by
  obtain ⟨S,e,_⟩ := deRhamMoment_section ι K h
  intro v
  exact ⟨S *ᵥ v, by rw [mulVec_mulVec, e, one_mulVec]⟩

end

lemma hol_rep {x y : p.C} (q : πpath x y) {k : ℕ} (h : k ≤ n) :
    (k.factorial : ℂ) * (hol n q).val (List.replicate k false) = (logPath q)^k := by
  change _ * (p.series n).app q _ = _
  rw [p.series_app, holonomy_apply _ _ (show (Bound.fin n).Allows
    (List.replicate k false).length by rw [List.length_replicate]; exact h)]
  have e := (holonomy_shuffle (poleForm p.punct) (q.map p.equiv)).factorial_mul_replicate false k
  simpa [holonomy_apply, logPath] using e

variable [DecidableEq ι]

lemma deRhamMoment_cmp_bettiTensor (t : Site p ι) (h : d ≤ n) (g : ι → Loop p) :
    deRhamMoment ι ℂ h *ᵥ ((cmp n t).val *ᵥ bettiTensor ℂ n g) =
      affMat d (tatePeriod • 1) t.log *ᵥ evalVec d (fun i => (wind (g i) : ℂ)) := by
  ext m
  rw [deRhamMoment_mulVec, cmp, tensorFamily_val, bettiTensor, piKronecker_mulVec, piKVec_apply, fac,
    Nat.cast_prod, ← Finset.prod_mul_distrib, affMat_mulVec_evalVec, smul_mulVec,
    one_mulVec, evalVec_eq, monoEval_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [cmp1_bet, Series.coeff_eq]
  refine (hol_rep _ ((m.val.le_degree i).trans (m.le.trans h))).trans ?_
  rw [logPath_thru]
  rfl

/-! ## Betti -/

variable (ι) in
def bettiMoment (_h : d ≤ n) : Matrix (Mon ι d) (Ix n ι) ℤ :=
  toLin'.symm ((posMany ι ℤ n).constr ℤ (fun w => evalVec d
    (fun i => ((w i).val.count false : ℤ))))

lemma wind_wordPath (p : Pole) (w) :
    wind (p.basis.wordPath p.one p.one w) = (w.count false : ℤ) := by
  induction w with
  | nil =>
    rw [PathBasis.wordPath_nil, PathBasis.refPath_self]
    exact wind_one
  | cons i w ih =>
    rw [p.basis.wordPath_cons]
    have h := wind_mul (p.basis.gen p.one i : Loop p) (p.basis.wordPath p.one p.one w)
    refine h.trans ?_
    rw [ih, wind, bet_def, p.basis.betti_gen]
    cases i <;> simp [add_comm]

lemma bettiMoment_bet_invariance (h : d ≤ n) (g : ι → Loop p)
    (R : Type*) [CommRing R] :
    ((bettiMoment ι h).map (Int.castRingHom R) *ᵥ bettiTensor R n g =
      evalVec d (fun i => (wind (g i) : R))) ↔
    (∀ m, ((bettiMoment ι h *ᵥ bettiTensor ℤ n g) m : R) =
      ((evalVec d (wind ∘ g) m : ℤ) : R)) := by
  let f := Int.castRingHom R
  change _ ↔ ∀ m, f (_) = f (_)
  simp only [f.map_mulVec, map_bettiTensor, map_evalVec, ← funext_iff]
  rfl

/-- The moment projection intertwines comparisons. -/
lemma deRhamMoment_cmp (t : Site p ι) (h : d ≤ n) :
    deRhamMoment ι ℂ h * (cmp n t).val =
      affMat d (tatePeriod • 1) t.log * (bettiMoment ι h).map (Int.castRingHom ℂ) := by
  apply toLin'.injective
  apply (posMany ι ℂ n).ext
  intro w
  rw [posMany_eq ι p, toLin'_apply, toLin'_apply,
    ← mulVec_mulVec, deRhamMoment_cmp_bettiTensor, ← mulVec_mulVec]
  refine congrArg _ ((bettiMoment_bet_invariance ..).mpr ?_).symm
  simp only [Function.comp_def, wind_wordPath]
  intro m
  rw [← posMany_eq, ← toLin'_apply, bettiMoment, LinearEquiv.apply_symm_apply,
    Module.Basis.constr_basis]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma Site.log_one : Site.log (1 : Site p ι) = 0 := by ext; simp [Site.log]

variable (ι) in
lemma stretch_eq (d : ℕ) (x : ℂ) :
    affMat d (x • (1 : Matrix ι ι ℂ)) 0 =
      diagonal (fun m => x ^ m.val.degree) := by
  rw [show x • (1 : Matrix ι ι ℂ) = diagonal (fun _ => x) by
          ext; simp [diagonal_apply, Matrix.one_apply], affMat_diagonal]
  congr 1
  ext m; simp [evalVec_eq, monoEval_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum]

lemma bettiMoment_bettiTensor_int (h : d ≤ n) (g : ι → Loop p) :
    bettiMoment ι h *ᵥ bettiTensor ℤ n g = evalVec d (wind ∘ g) := by
  suffices e : (bettiMoment ι h).map (Int.castRingHom ℂ) *ᵥ bettiTensor ℂ n g =
      evalVec d (fun i => (wind (g i) : ℂ)) from
    funext fun m => Int.cast_injective (α := ℂ) ((bettiMoment_bet_invariance ..).mp e m)
  have ht := deRhamMoment_cmp_bettiTensor (t := 1) h g
  rw [mulVec_mulVec, deRhamMoment_cmp, Site.log_one, stretch_eq, ← mulVec_mulVec] at ht
  ext m
  replace ht := congrFun ht m
  rw [mulVec_diagonal, mulVec_diagonal] at ht
  exact mul_left_cancel₀ (pow_ne_zero _ tatePeriod_ne_zero) ht

lemma bettiMoment_bettiTensor (R : Type*) [CommRing R] (h : d ≤ n) (g : ι → Loop p) :
    (bettiMoment ι h).map (Int.castRingHom R) *ᵥ bettiTensor R n g =
      evalVec d (fun i => (wind (g i) : R)) :=
  (bettiMoment_bet_invariance ..).mpr (by rw [bettiMoment_bettiTensor_int]; intros; rfl)

/-- On each weight grade the two projections agree; lower projection vanishes. -/
lemma bettiMoment_eq (h : d ≤ n) (m : Mon ι d) (w) (he : m.val.degree ≤ deg w) :
    bettiMoment ι h m w = deRhamMoment ι ℤ h m w := by
  let p : Pole := ⟨2, by decide, by decide⟩
  have e := congrFun (congrFun (deRhamMoment_cmp (1 : Site p ι) h).symm m) w
  rw [Site.log_one, stretch_eq, diagonal_mul] at e
  simp only [Matrix.map_apply, mul_apply, deRhamMoment, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at e
  rw [gradedScaling_cmp n _ _ w (by rwa [deg_monomialIndex]), deg_monomialIndex] at e
  apply (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
  apply mul_left_cancel₀ (pow_ne_zero m.val.degree tatePeriod_ne_zero)
  rw [e, deRhamMoment, of_apply, apply_ite (Int.castRingHom ℂ), map_natCast, map_zero]
  simp [mul_comm]

variable (ι) in
lemma ge_bettiMoment (h : d ≤ n) :
    ShiftGE (fun m => m.val.degree) (fun w => deg w) 0 (bettiMoment ι h) := by
  intro m w ht
  rw [bettiMoment_eq h m w (by dsimp at ht; omega)]
  exact (homog_deRhamMoment ι ℤ h).ge ht

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
