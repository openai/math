module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Jordan basis adapted to monodromy weights

An elementary construction of a Jordan basis. We also normalize chains so the
conjugate-transpose operator in these coordinates fits an sl2-triple.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Module Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

structure SplitMW (N : Matrix n n ℂ) where
  P : Matrix n n ℂ
  unit : IsUnit P
  w : n → ℤ
  sum : ∑ i, w i = 0
  compat {a : ℤ} {x : n → ℂ} : x ∈ mw N a ↔ ∀ i, a < w i → (P⁻¹ *ᵥ x) i = 0

def diagW (w : n → ℤ) : Matrix n n ℂ := diagonal (fun i => w i)

def SplitMW.nil {N : Matrix n n ℂ} (J : SplitMW N) := J.P⁻¹ * N * J.P

def StdNil (w : n → ℤ) (F : Matrix n n ℂ) : Prop :=
  (∀ i j, w i ≠ w j - 2 → F i j = 0) ∧
  Fᴴ * F - F * Fᴴ = diagW w

def SplitMW.Standard {N : Matrix n n ℂ} (J : SplitMW N) : Prop := StdNil J.w J.nil

namespace Chains

/-!
Take a basis of ker N adapted to its intersections with images of powers, by maximizing
total height (`heads_full`). Lift each element as high as possible to get chains.
The chain vectors (`vec`, entries rescaled) are independent — apply a highest relevant
power — and span `mw` via the expected outputs (`mw_le_of_vec`), inductively subtracting
lifts at each stage. With our scaling the conjugate transpose is a raising operator;
we check this using cyclic indexing on each chain.
-/

lemma replace {V ι : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [DecidableEq ι] (b : Basis ι ℂ V) (i : ι) (x : V) (hx : b.repr x i ≠ 0) :
    ∃ b' : Basis ι ℂ V, ∀ j, b' j = if j = i then x else b j := by
  let f := LinearMap.id + (b.coord i).smulRight (x - b i)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change v + b.coord i v • (x - b i) = 0 at hv
    have e := congrArg (b.coord i) hv
    rw [map_add, map_smul, map_sub, map_zero] at e
    have := (mul_eq_zero.mp (show b.coord i v * b.coord i x = 0 by
      simpa [mul_sub] using e)).resolve_right hx
    simpa only [this, zero_smul, add_zero] using hv
  refine ⟨b.map (LinearEquiv.ofBijective f ⟨hi, LinearMap.surjective_of_injective hi⟩), fun j => ?_⟩
  rw [Basis.map_apply]
  change f (b j) = _
  by_cases h:j=i <;> simp [f, h]

variable {N : Matrix n n ℂ}

abbrev K (N : Matrix n n ℂ) := LinearMap.ker N.toLin'
abbrev Ind (N : Matrix n n ℂ) := Fin (finrank ℂ (K N))

structure Heads (N : Matrix n n ℂ) where
  b : Basis (Ind N) ℂ (K N)
  ht : Ind N → ℕ
  u : Ind N → n → ℂ
  lift (i) : N^(ht i) *ᵥ u i = b i

def Heads.full (a : Heads N) : Prop :=
  ∀ (v : K N) (j : ℕ), (v : n → ℂ) ∈ LinearMap.range (N^j).toLin' →
    ∀ i, a.ht i < j → a.b.repr v i = 0

lemma heads_full (hN : IsNilpotent N) : ∃ a : Heads N, a.full := by
  classical
  let S := Set.range (fun a : Heads N => ∑ i, a.ht i)
  have hne : S.Nonempty := by
    let b := finBasis ℂ (K N)
    exact ⟨_, ⟨b, 0, fun i => b i, by simp⟩, rfl⟩
  have hb : BddAbove S := by
    obtain ⟨m, hm⟩ := hN
    refine ⟨∑ _ : Ind N, m, ?_⟩
    rintro _ ⟨a, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    by_contra! h
    exact a.b.ne_zero i (Subtype.ext (by rw [← a.lift, pow_eq_zero_of_le h.le hm]; simp))
  obtain ⟨a, ha⟩ := Nat.sSup_mem hne hb
  refine ⟨a, ?_⟩
  rintro v j ⟨x, hx⟩ i h
  by_contra hz
  obtain ⟨b, hb'⟩ := replace a.b i v hz
  let c : Heads N :=
    ⟨b, fun l => if l=i then j else a.ht l, fun l => if l=i then x else a.u l, by
      intro l
      rw [hb']; split
      · exact hx
      · exact a.lift l⟩
  have hle := le_csSup hb (show ∑ l, c.ht l ∈ S from ⟨c, rfl⟩)
  rw [← ha] at hle
  apply hle.not_gt
  exact Finset.sum_lt_sum (fun l _ => by by_cases g:l=i <;> simp [c, g, h.le])
    ⟨i, Finset.mem_univ _, by simpa [c] using h⟩

def factor (h k : ℕ) : ℂ := Real.sqrt (k * (h + 1 - k : ℝ))
def scale (h k : ℕ) : ℂ := ∏ j ∈ Finset.range k, factor h (j+1)

lemma factor_sq (h k : ℕ) (le : k ≤ h+1) :
    star (factor h k) * factor h k = k * (h + 1 - k : ℂ) := by
  have hp : 0 ≤ (h:ℝ) + 1 - k := sub_nonneg.mpr (by exact_mod_cast le)
  simpa [factor] using congrArg (fun x : ℝ => (x:ℂ))
    (Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg k) hp))

lemma scale_ne {h k : ℕ} (le : k ≤ h) : scale h k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hj' : (j:ℝ)+1 < h+1 := by
    rw [Finset.mem_range] at hj
    exact_mod_cast (show j+1 < h+1 by omega)
  unfold factor
  push_cast
  have := sub_pos.mpr hj'
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) this)).ne'

namespace Heads

variable (a : Heads N)

abbrev Idx := Σ i : Ind N, Fin (a.ht i + 1)

def raw (i : Ind N) (k : ℕ) : n → ℂ := N^(a.ht i - k) *ᵥ a.u i
def vec (p : a.Idx) := scale (a.ht p.1) p.2 • a.raw p.1 p.2
def wt (p : a.Idx) : ℤ := 2 * ((p.2:ℕ):ℤ) - a.ht p.1

lemma pow_raw (i : Ind N) (k) (le : k ≤ a.ht i) :
    N^k *ᵥ a.raw i k = a.b i := by
  rw [raw, mulVec_mulVec, ← pow_add, Nat.add_sub_of_le le, a.lift]

lemma pow_high (i : Ind N) (k) (le : k ≤ a.ht i) {l} (h : k < l) :
    N^l *ᵥ a.raw i k = 0 := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [pow_succ', ← mulVec_mulVec, pow_raw _ _ _ le]; exact (a.b i).property
  | succ l _ ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_zero]

lemma vec_mem (p : a.Idx) : a.vec p ∈ mw N (a.wt p) := by
  apply Submodule.smul_mem
  exact mem_mw (k := p.2) (by unfold wt; omega)
    (a.pow_high p.1 p.2 (by omega) (by omega))

lemma independent : LinearIndependent ℂ a.vec := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg p
  by_contra hp
  obtain ⟨⟨i, k⟩, hik, max⟩ := Finset.exists_max_image (Finset.univ.filter (fun q => g q ≠ 0))
    (fun q => q.2.val) ⟨p, by simpa⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hik max
  obtain ⟨f, hf⟩ := (a.b.coord i).exists_extend
  have hb (j) : f (a.b j) = if j=i then 1 else 0 := by
    simpa [Finsupp.single_apply] using DFunLike.congr_fun hf (a.b j)
  let F := f.comp (N^k.val).mulVecLin
  have h := congrArg F hg
  rw [map_zero, map_sum, Finset.sum_eq_single (⟨i, k⟩ : a.Idx)] at h
  · rw [vec, map_smul, map_smul] at h
    change g ⟨i, k⟩ * (scale _ _ * f (N^k.val *ᵥ a.raw i k)) = 0 at h
    rw [pow_raw _ _ _ (by omega), hb, ite_eq_left rfl, mul_one] at h
    exact (mul_ne_zero hik (scale_ne (by omega))) h
  · rintro ⟨j, l⟩ _ hne
    by_cases hz:g ⟨j, l⟩=0
    · simp [hz]
    suffices hf0 : f (N^k.val *ᵥ a.raw j l) = 0 by simp [vec, F, hf0]
    rcases (show l.val ≤ k.val from max _ hz).lt_or_eq with hlt | he
    · rw [pow_high _ _ _ (by omega) hlt, map_zero]
    · have hji : j ≠ i := by rintro rfl; exact hne (by rw [Fin.ext he])
      rw [← he, pow_raw _ _ _ (by omega), hb, ite_eq_right hji]
  · simp

lemma mw_le_of_vec (ha : a.full) {s : Submodule ℂ (n → ℂ)} {r : ℤ}
    (h : ∀ p, a.wt p ≤ r → a.vec p ∈ s) : mw N r ≤ s := by
  suffices ∀ (j l : ℕ), (l:ℤ)-1-j ≤ r → ∀ x ∈ LinearMap.range (N^j).toLin',
      N^l *ᵥ x = 0 → x ∈ s from
    mw_le.mpr fun j k hk v => this j (k+1) (by omega) _ ⟨v, rfl⟩
  intro j l
  induction l with
  | zero =>
    intro _ x _ hx
    simp only [pow_zero, one_mulVec] at hx
    exact hx ▸ zero_mem _
  | succ k ih =>
    intro hk x hx hz
    let v : K N := ⟨N^k *ᵥ x, by
      change N *ᵥ N^k *ᵥ x = 0
      rwa [mulVec_mulVec, ← pow_succ']⟩
    have hv : (v:n → ℂ) ∈ LinearMap.range (N^(k+j)).toLin' := by
      obtain ⟨z, rfl⟩ := hx
      exact ⟨z, by rw [pow_add]; exact (mulVec_mulVec ..).symm⟩
    suffices (v:n → ℂ) ∈ Submodule.map (N^k).toLin' (s ⊓ LinearMap.range (N^j).toLin') by
      obtain ⟨y, ⟨hy, hy'⟩, he⟩ := this
      have := ih (by omega) (x-y) (sub_mem hx hy') (by rw [mulVec_sub];exact sub_eq_zero.mpr he.symm)
      exact (sub_add_cancel x y) ▸ add_mem this hy
    rw [← a.b.sum_repr v, Submodule.coe_sum]
    apply Submodule.sum_mem
    intro i _
    by_cases hlt:a.ht i < k+j
    · rw [ha v _ hv i hlt, zero_smul]
      exact zero_mem _
    rw [Submodule.coe_smul_of_tower]
    apply Submodule.smul_mem
    have hle : k ≤ a.ht i := by omega
    refine ⟨a.raw i k, ⟨?_, ?_⟩, a.pow_raw i k hle⟩
    · exact (s.smul_mem_iff (scale_ne hle)).mp (h ⟨i, ⟨k, by omega⟩⟩ (by
        change 2*(k:ℤ) - a.ht i ≤ r
        omega))
    · refine ⟨N^(a.ht i-k-j) *ᵥ a.u i, ?_⟩
      rw [toLin'_apply, mulVec_mulVec, ← pow_add, Nat.add_sub_of_le (by omega)]
      rfl

def step : Equiv.Perm a.Idx :=
  Equiv.sigmaCongrRight fun i => Equiv.addRight (1 : Fin (a.ht i + 1))

def c (p : a.Idx) : ℂ := factor (a.ht p.1) p.2

lemma c_wt (p : a.Idx) (h : a.wt p ≠ a.wt (a.step p) - 2) :
    a.c (a.step p) = 0 := by
  obtain ⟨i, k⟩ := p
  change factor (a.ht i) (k+1).val = _
  change 2 * (k.val:ℤ) - a.ht i ≠ 2 * ((k+1).val:ℤ) - a.ht i - 2 at h
  rw [Fin.val_add_one] at h ⊢
  split
  · simp [factor]
  · rename_i h'; rw [ite_eq_right h'] at h; omega

lemma c_sq_sub (p : a.Idx) :
    star (a.c p) * a.c p - star (a.c (a.step p)) * a.c (a.step p) = a.wt p := by
  obtain ⟨i, k⟩ := p
  change star (factor (a.ht i) k.val) * factor (a.ht i) k.val -
    star (factor (a.ht i) (k+1).val) * factor (a.ht i) (k+1).val =
    ((2*(k.val:ℤ) - a.ht i : ℤ):ℂ)
  rw [factor_sq _ _ k.isLt.le, factor_sq _ _ (k+1).isLt.le, Fin.val_add_one]
  split
  · subst k; simp; ring
  · push_cast; ring

lemma nil_step (p : a.Idx) : N *ᵥ a.vec (a.step p) = a.c (a.step p) • a.vec p := by
  obtain ⟨i, k⟩ := p
  change N *ᵥ scale (a.ht i) (k+1).val • a.raw i (k+1).val =
    factor (a.ht i) (k+1).val • scale (a.ht i) k.val • a.raw i k.val
  rw [Fin.val_add_one, mulVec_smul]
  split
  · have := a.pow_high i 0 (by omega) (show 0 < 1 from Nat.zero_lt_succ _)
    rw [pow_one] at this
    rw [this]; simp [factor]
  · rename_i h
    have hk : k.val < a.ht i := k.le_last.lt_of_ne h
    rw [raw, mulVec_mulVec, ←pow_succ', show a.ht i-(k.val+1)+1=a.ht i-k.val by omega,
      scale, Finset.prod_range_succ, ← smul_assoc]
    simp [raw, scale, mul_comm]

lemma equiv (hN : IsNilpotent N) (ha : a.full) : Nonempty (n ≃ a.Idx) := by
  refine ⟨(Pi.basisFun ℂ n).indexEquiv (Basis.mk a.independent ?_)⟩
  obtain ⟨k, hk⟩ := hN
  intro x _
  refine (a.mw_le_of_vec ha (r := k) (fun p _ => Submodule.subset_span (Set.mem_range_self p))) ?_
  simpa using mem_mw (N := N) (j := 0) (k := k) (v := x) (a := k) (by omega)
    (by rw [pow_succ, hk, zero_mul, zero_mulVec])

end Heads
end Chains

lemma mulVec_sum_col {m n : Type*} [Fintype n] (P : Matrix m n ℂ) (v : n → ℂ) :
    P *ᵥ v = ∑ i, v i • P.col i := by ext; simp [mulVec, dotProduct, col, mul_comm]

lemma sum_col_inv (P : Matrix n n ℂ) (hP : IsUnit P) (v : n → ℂ) :
    ∑ i, (P⁻¹ *ᵥ v) i • P.col i = v := by
  rw [←mulVec_sum_col, mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
    one_mulVec]

lemma inv_col (P : Matrix n n ℂ) (hP : IsUnit P) (i j : n) :
    (P⁻¹ *ᵥ P.col j) i = if i=j then 1 else 0 := by
  change (P⁻¹*P) i j = _
  rw [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP), one_apply]

lemma StdNil.sum {w : n → ℤ} {F : Matrix n n ℂ} (h : StdNil w F) :
    ∑ i, w i = 0 := by
  have t := congrArg Matrix.trace h.2
  rw [trace_sub, trace_mul_comm, sub_self, diagW, trace_diagonal] at t
  exact_mod_cast t.symm

/-- Jordan basis normalized in each chain, for a nilpotent matrix. -/
theorem exists_standard {N : Matrix n n ℂ} (hN : IsNilpotent N) :
    ∃ J : SplitMW N, J.Standard := by
  obtain ⟨a, ha⟩ := Chains.heads_full hN
  obtain ⟨e⟩ := a.equiv hN ha
  let w := a.wt ∘ e
  let P : Matrix n n ℂ := .of fun i j => a.vec (e j) i
  have hu : IsUnit P := linearIndependent_cols_iff_isUnit.mp
    (a.independent.comp e e.injective)
  let F := P⁻¹*N*P
  let σ : Equiv.Perm n := e.trans (a.step.trans e.symm)
  have es (i : n) : e (σ i) = a.step (e i) := e.apply_symm_apply _
  have hF (i j) : F i j = if σ i=j then a.c (e j) else 0 := by
    obtain ⟨k, rfl⟩ := σ.surjective j
    change ((P⁻¹*N) *ᵥ a.vec (e (σ k))) i = _
    rw [es, ←mulVec_mulVec, a.nil_step, mulVec_smul, show a.vec (e k) = P.col k from rfl]
    simp [inv_col P hu]
  have std : StdNil w F := by
    constructor
    · intro i j h
      rw [hF]
      split
      · subst j; rw [es]
        apply a.c_wt
        simpa [w, es] using h
      · rfl
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (σ.symm i), Finset.sum_eq_single (σ i)]
    · simp only [conjTranspose_apply, hF, σ.apply_symm_apply, ite_true, σ.injective.eq_iff]
      by_cases hi:i=j
      · subst j
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm (a.c (e (σ i))), es, a.c_sq_sub]
        simp [diagW, w]
      · simp [hi, Ne.symm hi, diagW]
    · intro k _ hk; rw [hF, ite_eq_right (Ne.symm hk), zero_mul]
    · simp
    · intro k _ hk
      rw [conjTranspose_apply, hF, ite_eq_right (mt σ.eq_symm_apply.mpr hk),
        star_zero, zero_mul]
    · simp
  refine ⟨⟨P, hu, w, std.sum, ?_⟩, std⟩
  intro r x
  constructor
  · intro hx i hi
    let f := (LinearMap.proj i).comp P⁻¹.toLin'
    change x ∈ LinearMap.ker f
    refine a.mw_le_of_vec ha ?_ hx
    intro p hp
    obtain ⟨j, rfl⟩ := e.surjective p
    have hne : i ≠ j := by rintro rfl; exact hi.not_ge hp
    exact (inv_col P hu i j).trans (ite_eq_right hne)
  · intro h
    rw [←sum_col_inv P hu x]
    apply Submodule.sum_mem
    intro i _
    rcases lt_or_ge r (w i) with hlt | hle
    · rw [h i hlt, zero_smul]; exact zero_mem _
    exact Submodule.smul_mem _ _ (mw_mono N hle (a.vec_mem (e i)))

lemma perm_ne_zero {P : Matrix n n ℂ} (h : IsUnit P) :
    ∃ σ : Equiv.Perm n, ∀ i, P (σ i) i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_apply] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hσ ?_⟩
  rw [show ∏ j, P (σ j) j = 0 from Finset.prod_eq_zero (Finset.mem_univ i) hi]
  simp

namespace SplitMW

variable {N : Matrix n n ℂ} (J : SplitMW N)

lemma det : IsUnit J.P.det := (Matrix.isUnit_iff_isUnit_det _).mp J.unit

lemma col (i) : J.P.col i ∈ mw N (J.w i) :=
  J.compat.mpr fun j h => (inv_col _ J.unit j i).trans (ite_eq_right (by rintro rfl;exact lt_irrefl _ h))

lemma fits : FitsMW N J.P J.w := ⟨J.col, J.sum⟩

lemma perm {S : Matrix n n ℂ} {v : n → ℤ} (hu : IsUnit S) (hv : FitsMW N S v) :
    ∃ σ : Equiv.Perm n, ∀ i, J.w (σ i) = v i := by
  obtain ⟨σ, hσ⟩ := perm_ne_zero ((Matrix.isUnit_nonsing_inv_iff.mpr J.unit).mul hu)
  have le i : J.w (σ i) ≤ v i := not_lt.mp fun h => hσ i (J.compat.mp (hv.1 i) _ h)
  refine ⟨σ, fun i => ?_⟩
  by_contra h
  have e := Finset.sum_lt_sum (fun j _ => le j)
    ⟨i, Finset.mem_univ _, (le i).lt_of_ne h⟩
  rw [Equiv.sum_comp σ, J.sum, hv.2] at e
  exact lt_irrefl _ e

lemma degree : 2 * (mwDegree N : ℤ) = ∑ i, (J.w i)^2 := by
  have h : ∃ w, ∃ S, IsUnit S ∧ FitsMW N S w := ⟨_, _, J.unit, J.fits⟩
  obtain ⟨S, hu, hv⟩ := h.choose_spec
  obtain ⟨σ, hσ⟩ := J.perm hu hv
  rw [mwDegree, dite_eq_left h]
  simp_rw [← hσ]
  rw [Equiv.sum_comp σ (fun i => (J.w i)^2)]
  have hd := Finset.dvd_sum (s := Finset.univ) (f := fun i => J.w i * (J.w i+1))
    (fun i _ => Int.two_dvd_mul_add_one _)
  simp only [mul_add, ←sq, mul_one, Finset.sum_add_distrib, J.sum, add_zero] at hd
  have : 0 ≤ ∑ i, (J.w i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  omega

def rebase {N' : Matrix n n ℂ} (h : mw N = mw N') : SplitMW N' where
  P := J.P
  unit := J.unit
  w := J.w
  sum := J.sum
  compat := by rw [←h]; exact J.compat

include J in
lemma degree_eq {N' : Matrix n n ℂ} (h : mw N = mw N') :
    mwDegree N = mwDegree N' := by
  have := J.degree.trans (J.rebase h).degree.symm
  omega

lemma trace_std (h : J.Standard) : (J.nilᴴ * J.nil).trace = mwDegree N := by
  let E := J.nilᴴ
  let F := J.nil
  let Y := diagW J.w
  have hco : F*Y - Y*F = (2:ℂ) • F := by
    ext i j
    simp only [Y, diagW, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases he:J.w i = J.w j - 2
    · rw [he]; push_cast; ring
    · rw [show F i j = 0 from h.1 i j he]; ring
  have t : (Y*Y).trace = 2*(mwDegree N : ℂ) := by
    simp only [Y, diagW, diagonal_mul_diagonal, trace_diagonal]
    simp only [←sq]
    exact_mod_cast J.degree.symm
  have e := calc
    2 * (E * F).trace = (E * (F*Y - Y*F)).trace := by simp [hco]
    _ = ((E*F - F*E)*Y).trace := by
      rw [mul_sub, sub_mul, trace_sub, trace_sub, mul_assoc E F, ← mul_assoc E Y, trace_mul_comm (E*Y),
        mul_assoc]
    _ = 2 * mwDegree N := by rw [show E*F - F*E = Y from h.2, t]
  exact mul_left_cancel₀ (by norm_num) e

def Y := J.P * diagW J.w * J.P⁻¹

end SplitMW
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
